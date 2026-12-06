// Copyright (c) 2012- PPSSPP Project.

// This program is free software: you can redistribute it and/or modify
// it under the terms of the GNU General Public License as published by
// the Free Software Foundation, version 2.0 or later versions.

// This program is distributed in the hope that it will be useful,
// but WITHOUT ANY WARRANTY; without even the implied warranty of
// MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
// GNU General Public License 2.0 for more details.

// A copy of the GPL 2.0 should have been included with the program.
// If not, see http://www.gnu.org/licenses/

// Official git repository and contact information can be found at
// https://github.com/hrydgard/ppsspp and http://www.ppsspp.org/.

#include <atomic>
#include <mutex>
#include <algorithm>

#include "Common/Common.h"
#include "Common/File/Path.h"
#include "Common/Serialize/Serializer.h"
#include "Common/Serialize/SerializeFuncs.h"
#include "Common/Data/Collections/FixedSizeQueue.h"
#include "Common/System/System.h"
#include "Common/Math/SIMDHeaders.h"
#include "Common/StringUtils.h"

#include "Core/Config.h"
#include "Core/CoreTiming.h"
#include "Core/MemMapHelpers.h"
#include "Core/Reporting.h"
#include "Core/System.h"
#include "Core/WaveFile.h"
#include "Core/ELF/ParamSFO.h"
#include "Core/HLE/sceKernelTime.h"
#include "Core/HLE/ErrorCodes.h"
#include "Core/HLE/HLE.h"
#include "Core/HLE/__sceAudio.h"
#include "Core/HLE/sceAudio.h"
#include "Core/HLE/sceKernel.h"
#include "Core/HLE/sceKernelThread.h"
#include "Core/HLE/sceKernelInterrupt.h"
#include "Core/HW/MeMMIO.h"
#include "Core/MIPS/MeCore.h"
#include "Core/Util/AudioFormat.h"

#include <cctype>
#include <cmath>
#include <cstdlib>
#include <map>
#include <random>
#include <memory>
#include <cstring>
#include <string>
#include <vector>

// MP3 decoding for replace audio is optional: it is only compiled in if minimp3 is in the tree.
// If MINIMP3_IMPLEMENTATION is already defined in another file, remove the define below.
#if defined(__has_include)
#if __has_include("ext/minimp3/minimp3_ex.h")
#define MINIMP3_IMPLEMENTATION
#include "ext/minimp3/minimp3_ex.h"
#define REPLACE_AUDIO_HAS_MP3 1
#endif
#endif

// Should be used to lock anything related to the outAudioQueue.
// atomic locks are used on the lock. TODO: make this lock-free
std::atomic_flag atomicLock_;

int eventAudioUpdate = -1;

// TODO: This is now useless and should be removed. Just scared of breaking states.
int eventHostAudioUpdate = -1;

int mixFrequency = 44100;
int srcFrequency = 0;

const int hwSampleRate = 44100;
const int hwBlockSize = 64;

static int audioIntervalCycles;
static int audioHostIntervalCycles;

static s32 *mixBuffer;
static s16 *clampedMixBuffer;
WaveFileWriter g_wave_writer;
static bool m_logAudio;

// ---- Channel diagnostics ----
// While recording, counts per audio source how many mixed blocks it was audible in and its peak.
// Sources: 0..PSP_AUDIO_CHANNEL_MAX-1 = PSP audio channels, then SRC, then ME.
// Written to <dump name>_channels.txt next to the dump WAV. Does not touch the mix itself.
struct ChannelDiag {
	u32 totalBlocks = 0;
	std::vector<u32> activeBlocks;
	std::vector<s32> peak;
	std::string file;
	// Per-source WAV dump (g_Config.bDumpAudioPerChannel). Same indexing as activeBlocks.
	std::string base;
	std::vector<std::unique_ptr<WaveFileWriter>> writers;
	std::vector<char> writerFailed;
};
static ChannelDiag g_diag;
// Which random replace file was chosen when, written into the _channels.txt summary.
static std::string g_replaceLog;

// ---- Track fingerprint ----
// Each PSP audio channel gets an id for whatever it is playing: a hash of the first few thousand
// non-silent raw frames after a silence, taken before channel volume. The same track starting the
// same way gives the same id, so dumps and replace files can be matched by name.
struct ChannelFingerprint {
	u64 hash = 0xcbf29ce484222325ULL;
	u32 frames = 0;        // Non-silent frames hashed so far.
	u32 blocks = 0;        // Audible blocks since this track started.
	u32 lastAudible = 0;   // g_audioBlockNo of the last audible block.
	u32 generation = 0;    // Goes up every time a new track starts on the channel.
	u32 id = 0;            // The hash, once done.
	bool done = false;
	bool seen = false;
};
static std::vector<ChannelFingerprint> g_fp;
static u32 g_audioBlockNo = 0;
static const u32 kFingerprintFrames = 4096;     // About 0.1 seconds of sound.
static const u32 kFingerprintMaxBlocks = 2756;  // Give up waiting for more after about 4 seconds.
static const int kReplaceHoldBlocks = 344;      // About 0.5 seconds of audio.

// Per-track WAV dump state for the PSP channels (g_Config.bDumpAudioPerChannel).
struct TrackDump {
	std::vector<s16> pending;  // Blocks of a track whose id is not known yet.
	u32 generation = 0;
	bool collecting = false;
	u32 silentRun = 0;
};
static std::vector<TrackDump> g_trackDump;
static std::string g_hashBase;  // <audio dir>/<DiscID>

static void DiagReset(const Path &wavFile) {
	std::string s = wavFile.ToString();
	if (s.size() > 4 && s.compare(s.size() - 4, 4, ".wav") == 0)
		s.resize(s.size() - 4);
	g_diag.file = s + "_channels.txt";
	g_diag.base = s;
	g_diag.writers.clear();
	g_diag.writers.resize(PSP_AUDIO_CHANNEL_MAX + 2);
	g_diag.writerFailed.assign(PSP_AUDIO_CHANNEL_MAX + 2, 0);
	g_diag.totalBlocks = 0;
	g_replaceLog.clear();
	g_hashBase = (GetSysDirectory(DIRECTORY_AUDIO) / g_paramSFO.GetDiscID()).ToString();
	g_trackDump.assign(PSP_AUDIO_CHANNEL_MAX, TrackDump());
	for (size_t i = 0; i < g_trackDump.size() && i < g_fp.size(); i++) {
		// A track already running when recording starts is skipped; it would be a partial file.
		g_trackDump[i].generation = g_fp[i].generation;
	}
	g_diag.activeBlocks.assign(PSP_AUDIO_CHANNEL_MAX + 2, 0);
	g_diag.peak.assign(PSP_AUDIO_CHANNEL_MAX + 2, 0);
}

static void DiagWrite() {
	if (g_diag.file.empty() || g_diag.totalBlocks == 0)
		return;
	const double seconds = (double)g_diag.totalBlocks * hwBlockSize / 44100.0;
	std::string text = StringFromFormat("Durasi: %.0f detik (%u blok)\n", seconds, g_diag.totalBlocks);
	int used = 0;
	for (size_t i = 0; i < g_diag.activeBlocks.size(); i++) {
		if (g_diag.activeBlocks[i] == 0)
			continue;
		used++;
		std::string name;
		if (i < PSP_AUDIO_CHANNEL_MAX)
			name = StringFromFormat("ch%d", (int)i);
		else if (i == PSP_AUDIO_CHANNEL_MAX)
			name = "SRC";
		else
			name = "ME";
		const double pct = 100.0 * g_diag.activeBlocks[i] / g_diag.totalBlocks;
		const double db = 20.0 * log10(std::max(g_diag.peak[i], 1) / 32768.0);
		text += StringFromFormat("%-5s aktif %5.1f%%   puncak %.1f dB\n", name.c_str(), pct, db);
	}
	text += StringFromFormat("Sumber aktif: %d (hanya 1 berarti game sudah mencampur sendiri)\n", used);
	if (!g_replaceLog.empty())
		text += "\nReplace acak (detik rekaman):\n" + g_replaceLog;
	File::WriteStringToFile(true, text, Path(g_diag.file));
}

static std::string DiagFileSuffix(size_t i) {
	if (i < PSP_AUDIO_CHANNEL_MAX)
		return StringFromFormat("_ch%d", (int)i);
	if (i == PSP_AUDIO_CHANNEL_MAX)
		return "_src";
	return "_me";
}

// Appends one block of a source to its own WAV. The file is opened on the first audible block and
// padded with silence for the blocks before it, so all files line up with the mixed dump.
static void DiagWriteSource(int source, const s16 *samples, bool audible) {
	std::unique_ptr<WaveFileWriter> &w = g_diag.writers[source];
	if (!w) {
		if (!audible || g_diag.writerFailed[source])
			return;
		Path p(g_diag.base + DiagFileSuffix(source) + ".wav");
		File::CreateEmptyFile(p);
		w.reset(new WaveFileWriter());
		if (!w->Start(p, 44100)) {
			w.reset();
			g_diag.writerFailed[source] = 1;
			ERROR_LOG(Log::sceAudio, "Failed to start per-channel audio dump: %s", p.c_str());
			return;
		}
		w->SetSkipSilence(false);
		static const s16 silence[hwBlockSize * 2] = {};
		for (u32 b = 0; b < g_diag.totalBlocks; b++)
			w->AddStereoSamples(silence, hwBlockSize);
	}
	w->AddStereoSamples(samples, hwBlockSize);
}

// Appends one block of a PSP channel to a WAV named after the track's id:
// <audio dir>/<DiscID>_chN_<id>.wav. The first blocks of a track are held back until the id is known.
// An existing file is not overwritten, so delete it to record that track again.
static void DiagWriteTrack(int source, const s16 *samples, bool audible) {
	if (source < 0 || source >= (int)g_trackDump.size() || source >= (int)g_fp.size())
		return;
	TrackDump &t = g_trackDump[source];
	const ChannelFingerprint &f = g_fp[source];
	std::unique_ptr<WaveFileWriter> &w = g_diag.writers[source];
	if (f.generation != t.generation) {
		// A new track started on this channel: finish the previous file and start collecting.
		w.reset();
		t.pending.clear();
		t.generation = f.generation;
		t.collecting = true;
		t.silentRun = 0;
	}
	if (audible)
		t.silentRun = 0;
	else
		t.silentRun++;

	if (t.collecting) {
		if (t.silentRun > (u32)kReplaceHoldBlocks) {
			// The track ended before an id could be made.
			t.collecting = false;
			t.pending.clear();
			return;
		}
		t.pending.insert(t.pending.end(), samples, samples + hwBlockSize * 2);
		if (!f.done)
			return;
		t.collecting = false;
		Path p(g_hashBase + DiagFileSuffix(source) + StringFromFormat("_%08x", f.id) + ".wav");
		if (File::Exists(p)) {
			NOTICE_LOG(Log::sceAudio, "Track dump exists, not overwriting: %s", p.c_str());
			t.pending.clear();
			return;
		}
		File::CreateEmptyFile(p);
		w.reset(new WaveFileWriter());
		if (!w->Start(p, 44100)) {
			w.reset();
			ERROR_LOG(Log::sceAudio, "Failed to start track audio dump: %s", p.c_str());
			t.pending.clear();
			return;
		}
		w->SetSkipSilence(false);
		NOTICE_LOG(Log::sceAudio, "Recording track dump: %s", p.c_str());
		for (size_t off = 0; off + hwBlockSize * 2 <= t.pending.size(); off += hwBlockSize * 2)
			w->AddStereoSamples(t.pending.data() + off, hwBlockSize);
		t.pending.clear();
		return;
	}

	if (!w)
		return;
	if (t.silentRun > (u32)kReplaceHoldBlocks) {
		// Long silence: the track is over, close the file.
		w.reset();
		return;
	}
	w->AddStereoSamples(samples, hwBlockSize);
}

// before = copy of mixBuffer taken just before the source was mixed.
static void DiagAccumulate(int source, const s32 *before) {
	if (source < 0 || source >= (int)g_diag.activeBlocks.size())
		return;
	s16 delta[hwBlockSize * 2];
	s32 pk = 0;
	for (int i = 0; i < hwBlockSize * 2; i++) {
		s32 d = mixBuffer[i] - before[i];
		delta[i] = clamp_s16(d);
		if (d < 0)
			d = -d;
		if (d > pk)
			pk = d;
	}
	if (pk > 0) {
		g_diag.activeBlocks[source]++;
		if (pk > g_diag.peak[source])
			g_diag.peak[source] = pk;
	}
	if (g_Config.bDumpAudioPerChannel) {
		if (source < PSP_AUDIO_CHANNEL_MAX)
			DiagWriteTrack(source, delta, pk > 0);
		else
			DiagWriteSource(source, delta, pk > 0);
	}
}

static void DiagBlockDone() {
	g_diag.totalBlocks++;
	// About every 5 seconds of audio, so the file is useful even if the app is killed.
	if (g_diag.totalBlocks % 3445 == 0)
		DiagWrite();
}

// ---- Per-source replace audio ----
// Same idea as the whole-mix replace below, but applied to a single source: a PSP audio channel
// (0..PSP_AUDIO_CHANNEL_MAX-1), SRC or ME. Files in <audio dir>/replace/:
// <DiscID>_ch4.wav/.mp3, <DiscID>_ch4_1.wav ... _ch4_32 : replace channel 4's sound only.
//   With several files, one is picked at random each time the channel starts sounding again
//   and each time a file ends.
// <DiscID>_ch4_mix.wav/.mp3 (and _mix_1 ...)             : mixed on top of channel 4's sound.
// Also _src and _me. Numbers match the _channels.txt summary.
// The replacement only plays (looping) while the original source is audible, plus a short hold.
struct SourceReplace {
	std::vector<std::vector<s16>> tracks;  // Candidate files; one is picked at random.
	std::vector<std::string> names;
	int cur = -1;
	size_t pos = 0;
	bool active = false;
	bool replaceGame = false;
	int hold = 0;
	// ids[i] != 0 means track i is named by the hash of the sound it replaces; 0 = numbered file.
	std::vector<u32> ids;
	std::vector<char> modes;      // 1 = replaces the original, 0 = mixed on top.
	std::map<u32, int> hashIndex; // id -> track index (or -1 if there is no such file).
	bool waiting = false;         // A track started and its id is not known yet.
};
static std::vector<SourceReplace> g_replaceSrc;
static std::string g_replaceId;   // DiscID the per-source replace files belong to.
static Path g_replaceDir;
static bool g_replaceSrcAny = false;

static std::string ReplaceSourceSuffix(int i) {
	if (i < PSP_AUDIO_CHANNEL_MAX)
		return StringFromFormat("_ch%d", i);
	if (i == PSP_AUDIO_CHANNEL_MAX)
		return "_src";
	return "_me";
}

// ---- Replace audio ----
// A user-supplied WAV/MP3 that is looped into the mix. Stored as 44.1kHz stereo s16.
// <DiscID>.wav/.mp3     in SYSTEM/AUDIO/replace/ : replaces the game's audio completely.
// <DiscID>_mix.wav/.mp3 in SYSTEM/AUDIO/replace/ : is mixed on top of the game's audio.
// Whatever ends up in mixBuffer is also what the audio dump (bDumpAudio) records.
struct ReplaceAudio {
	std::vector<s16> samples;
	size_t pos = 0;
	bool active = false;
	bool replaceGame = false;
};
static ReplaceAudio g_replace;
static bool g_replaceChecked = false;

// Converts interleaved s16 input of any rate / channel count to stereo 44.1kHz (linear interpolation).
static void ConvertToStereo44k(const s16 *in, size_t frames, int channels, int hz, std::vector<s16> &out) {
	out.clear();
	if (!in || frames == 0 || channels < 1 || hz < 1)
		return;
	size_t outFrames = (size_t)((u64)frames * hwSampleRate / hz);
	if (outFrames == 0)
		return;
	out.resize(outFrames * 2);
	for (size_t i = 0; i < outFrames; i++) {
		double srcPos = (double)i * hz / hwSampleRate;
		size_t i0 = (size_t)srcPos;
		if (i0 >= frames)
			i0 = frames - 1;
		size_t i1 = std::min(i0 + 1, frames - 1);
		float f = (float)(srcPos - (double)i0);
		for (int c = 0; c < 2; c++) {
			int ch = channels == 1 ? 0 : c;
			float a = in[i0 * channels + ch];
			float b = in[i1 * channels + ch];
			out[i * 2 + c] = (s16)(a + (b - a) * f);
		}
	}
}

// 16-bit PCM only.
static bool DecodeWavReplace(const std::string &data, std::vector<s16> &out) {
	const u8 *p = (const u8 *)data.data();
	const size_t n = data.size();
	if (n < 12 || memcmp(p, "RIFF", 4) != 0 || memcmp(p + 8, "WAVE", 4) != 0)
		return false;
	int channels = 0, hz = 0, bits = 0, tag = 0;
	u64 off = 12;
	while (off + 8 <= n) {
		u32 sz;
		memcpy(&sz, p + off + 4, 4);
		const u8 *body = p + off + 8;
		const size_t avail = n - (size_t)off - 8;
		if (memcmp(p + off, "fmt ", 4) == 0 && avail >= 16) {
			u16 t, ch, b;
			u32 r;
			memcpy(&t, body, 2);
			memcpy(&ch, body + 2, 2);
			memcpy(&r, body + 4, 4);
			memcpy(&b, body + 14, 2);
			tag = t;
			channels = ch;
			hz = (int)r;
			bits = b;
		} else if (memcmp(p + off, "data", 4) == 0) {
			if (channels < 1 || hz < 1 || bits != 16 || (tag != 1 && tag != 0xFFFE))
				return false;
			size_t bytes = std::min<size_t>(sz, avail);
			size_t frames = bytes / (2 * (size_t)channels);
			std::vector<s16> tmp(frames * channels);
			if (!tmp.empty())
				memcpy(tmp.data(), body, tmp.size() * sizeof(s16));
			ConvertToStereo44k(tmp.data(), frames, channels, hz, out);
			return !out.empty();
		}
		off += 8 + (u64)sz + (sz & 1);
	}
	return false;
}

static bool DecodeMp3Replace(const std::string &data, std::vector<s16> &out) {
#ifdef REPLACE_AUDIO_HAS_MP3
	mp3dec_t dec;
	mp3dec_file_info_t info;
	memset(&info, 0, sizeof(info));
	mp3dec_load_buf(&dec, (const uint8_t *)data.data(), data.size(), &info, nullptr, nullptr);
	if (!info.buffer || info.samples == 0 || info.channels < 1) {
		free(info.buffer);
		return false;
	}
	ConvertToStereo44k((const s16 *)info.buffer, info.samples / info.channels, info.channels, info.hz, out);
	free(info.buffer);
	return !out.empty();
#else
	ERROR_LOG(Log::sceAudio, "Replace audio: MP3 support not compiled in (ext/minimp3 not found)");
	return false;
#endif
}

void __AudioReplaceStop() {
	g_replace = ReplaceAudio();
	g_replaceSrc.clear();
	g_replaceSrcAny = false;
	g_fp.clear();
}

// replaceGame = true silences the game's own audio, false mixes on top of it.
bool __AudioReplaceLoad(const Path &filename, bool replaceGame) {
	std::string data;
	if (!File::ReadBinaryFileToString(filename, &data) || data.empty()) {
		ERROR_LOG(Log::sceAudio, "Replace audio: could not read %s", filename.c_str());
		return false;
	}
	std::string ext = filename.GetFileExtension();
	for (char &c : ext)
		c = (char)tolower((unsigned char)c);

	std::vector<s16> decoded;
	bool ok = false;
	if (ext == ".wav") {
		ok = DecodeWavReplace(data, decoded);
	} else if (ext == ".mp3") {
		ok = DecodeMp3Replace(data, decoded);
	}
	if (!ok) {
		ERROR_LOG(Log::sceAudio, "Replace audio: failed to decode %s (need 16-bit PCM WAV or MP3)", filename.c_str());
		return false;
	}
	g_replace.samples = std::move(decoded);
	g_replace.pos = 0;
	g_replace.replaceGame = replaceGame;
	g_replace.active = true;
	NOTICE_LOG(Log::sceAudio, "Replace audio loaded: %s (%s)", filename.c_str(), replaceGame ? "replace" : "mix");
	return true;
}

// Looks for the per-game replace file. Done lazily on the first mix, since the game's ID may not
// be known yet at __AudioInit time.
static void LoadReplaceForGame() {
	__AudioReplaceStop();
	std::string id = g_paramSFO.GetDiscID();
	if (id.empty())
		return;
	Path dir = GetSysDirectory(DIRECTORY_AUDIO) / "replace";
	static const char *const exts[] = { ".wav", ".mp3" };
	for (int mix = 0; mix < 2; mix++) {
		for (const char *ext : exts) {
			Path p = dir / (id + (mix ? "_mix" : "") + ext);
			if (File::Exists(p) && __AudioReplaceLoad(p, mix == 0))
				return;
		}
	}
}

static bool LoadSourceReplaceFile(int source, const Path &filename, bool replaceGame, u32 id = 0) {
	std::string data;
	if (!File::ReadBinaryFileToString(filename, &data) || data.empty()) {
		ERROR_LOG(Log::sceAudio, "Replace audio: could not read %s", filename.c_str());
		return false;
	}
	std::string ext = filename.GetFileExtension();
	for (char &c : ext)
		c = (char)tolower((unsigned char)c);

	std::vector<s16> decoded;
	bool ok = false;
	if (ext == ".wav") {
		ok = DecodeWavReplace(data, decoded);
	} else if (ext == ".mp3") {
		ok = DecodeMp3Replace(data, decoded);
	}
	if (!ok) {
		ERROR_LOG(Log::sceAudio, "Replace audio: failed to decode %s (need 16-bit PCM WAV or MP3)", filename.c_str());
		return false;
	}
	SourceReplace &r = g_replaceSrc[source];
	r.tracks.push_back(std::move(decoded));
	r.names.push_back(filename.ToString());
	r.ids.push_back(id);
	r.modes.push_back(replaceGame ? 1 : 0);
	if (id == 0) {
		r.replaceGame = replaceGame;
	}
	r.active = true;
	g_replaceSrcAny = true;
	NOTICE_LOG(Log::sceAudio, "Replace audio loaded for source %d: %s (%s)", source, filename.c_str(), replaceGame ? "replace" : "mix");
	return true;
}

// Looks for <DiscID>_chN / _src / _me files. Done lazily together with the whole-mix replace.
static void LoadSourceReplacesForGame() {
	g_replaceSrc.assign(PSP_AUDIO_CHANNEL_MAX + 2, SourceReplace());
	g_replaceSrcAny = false;
	std::string id = g_paramSFO.GetDiscID();
	if (id.empty())
		return;
	Path dir = GetSysDirectory(DIRECTORY_AUDIO) / "replace";
	static const char *const exts[] = { ".wav", ".mp3" };
	for (int source = 0; source < (int)g_replaceSrc.size(); source++) {
		const std::string suffix = ReplaceSourceSuffix(source);
		for (int mix = 0; mix < 2; mix++) {
			const std::string stem = id + suffix + (mix ? "_mix" : "");
			int loaded = 0;
			// stem.wav, then stem_1.wav ... stem_32.wav (and the same as .mp3).
			for (int n = 0; n <= 32; n++) {
				const std::string name = n == 0 ? stem : stem + "_" + std::to_string(n);
				for (const char *ext : exts) {
					Path p = dir / (name + ext);
					if (File::Exists(p) && LoadSourceReplaceFile(source, p, mix == 0))
						loaded++;
				}
			}
			// Replace files win over _mix files for the same source.
			if (loaded > 0)
				break;
		}
	}
	// Files named by track id (<DiscID>_chN_<id>.wav) are looked up when a track starts, since the
	// ids are not known until then. That is possible whenever the replace folder exists.
	g_replaceId = id;
	g_replaceDir = dir;
	if (File::Exists(dir)) {
		for (int source = 0; source < PSP_AUDIO_CHANNEL_MAX && source < (int)g_replaceSrc.size(); source++)
			g_replaceSrc[source].active = true;
		g_replaceSrcAny = true;
	}
}

static void LogSourceTrack(int source, const SourceReplace &r, int n) {
	const std::string file = Path(r.names[n]).GetFilename();
	NOTICE_LOG(Log::sceAudio, "Replace audio source %d: playing %s", source, file.c_str());
	if (m_logAudio) {
		const double sec = (double)g_diag.totalBlocks * hwBlockSize / 44100.0;
		g_replaceLog += StringFromFormat("%7.1f  %s: %s\n", sec, ReplaceSourceSuffix(source).c_str() + 1, file.c_str());
	}
}

// Chooses among the numbered files (the ones without an id in their name). Never the same one
// twice in a row if there is a choice. Leaves cur = -1 if there are none.
static void PickSourceTrack(int source, SourceReplace &r) {
	std::vector<int> cand;
	for (int i = 0; i < (int)r.tracks.size(); i++) {
		if (r.ids[i] == 0)
			cand.push_back(i);
	}
	if (cand.empty()) {
		r.cur = -1;
		return;
	}
	static std::mt19937 rng((std::random_device())());
	int n;
	do {
		n = cand[rng() % cand.size()];
	} while (cand.size() > 1 && n == r.cur);
	r.cur = n;
	r.pos = 0;
	LogSourceTrack(source, r, n);
}

// Finds (and loads, the first time) the replace file named after this track id:
// <DiscID>_chN_<id> to replace the channel, <DiscID>_chN_mix_<id> to mix on top of it.
static int FindHashedTrack(int source, SourceReplace &r, u32 id) {
	auto it = r.hashIndex.find(id);
	if (it != r.hashIndex.end())
		return it->second;
	int found = -1;
	static const char *const exts[] = { ".wav", ".mp3" };
	const std::string idStr = StringFromFormat("_%08x", id);
	for (int mix = 0; mix < 2 && found < 0; mix++) {
		const std::string stem = g_replaceId + ReplaceSourceSuffix(source) + (mix ? "_mix" : "") + idStr;
		for (const char *ext : exts) {
			Path p = g_replaceDir / (stem + ext);
			if (File::Exists(p) && LoadSourceReplaceFile(source, p, mix == 0, id)) {
				found = (int)r.tracks.size() - 1;
				break;
			}
		}
	}
	r.hashIndex[id] = found;
	return found;
}

// Called right after a source was mixed. before = mixBuffer as it was before that source.
static void ApplySourceReplace(int source, const s32 *before) {
	if (source < 0 || source >= (int)g_replaceSrc.size())
		return;
	SourceReplace &r = g_replaceSrc[source];
	if (!r.active)
		return;
	bool audible = false;
	for (int i = 0; i < hwBlockSize * 2; i++) {
		if (mixBuffer[i] != before[i]) {
			audible = true;
			break;
		}
	}
	const bool wasPlaying = r.hold > 0;
	if (audible)
		r.hold = kReplaceHoldBlocks;
	else if (r.hold > 0)
		r.hold--;
	// The source started sounding again after being silent: a new track.
	if (audible && !wasPlaying) {
		r.cur = -1;
		r.pos = 0;
		if (source < PSP_AUDIO_CHANNEL_MAX) {
			// PSP channels are told apart by the track id, which takes about 0.1 seconds to make.
			r.waiting = true;
		} else {
			r.waiting = false;
			PickSourceTrack(source, r);
		}
	}
	if (r.waiting && source < (int)g_fp.size() && g_fp[source].done) {
		r.waiting = false;
		const int match = FindHashedTrack(source, r, g_fp[source].id);
		if (match >= 0) {
			r.cur = match;
			r.pos = 0;
			LogSourceTrack(source, r, match);
		} else {
			PickSourceTrack(source, r);
		}
	}
	const bool haveTrack = r.cur >= 0 && r.cur < (int)r.tracks.size();
	const bool replaceMode = haveTrack ? r.modes[r.cur] != 0 : (r.waiting && r.replaceGame);
	if (replaceMode) {
		// Take the original source's contribution back out of the mix.
		memcpy(mixBuffer, before, hwBlockSize * 2 * sizeof(s32));
	}
	if (r.hold <= 0 || !haveTrack)
		return;
	const std::vector<s16> *t = &r.tracks[r.cur];
	for (int s = 0; s < hwBlockSize; s++) {
		if (r.pos + 1 >= t->size()) {
			if (r.ids[r.cur] != 0) {
				// A file picked by track id loops itself.
				r.pos = 0;
			} else {
				// A numbered file: loop, switching to another file if there are several.
				PickSourceTrack(source, r);
				if (r.cur < 0)
					break;
				t = &r.tracks[r.cur];
			}
		}
		mixBuffer[s * 2] += (*t)[r.pos];
		mixBuffer[s * 2 + 1] += (*t)[r.pos + 1];
		r.pos += 2;
	}
}

static void MixReplaceAudio() {
	const size_t size = g_replace.samples.size();
	if (size < 2) {
		return;
	}
	if (g_replace.replaceGame) {
		memset(mixBuffer, 0, hwBlockSize * 2 * sizeof(s32));
	}
	for (int s = 0; s < hwBlockSize; s++) {
		if (g_replace.pos + 1 >= size)
			g_replace.pos = 0;
		mixBuffer[s * 2] += g_replace.samples[g_replace.pos];
		mixBuffer[s * 2 + 1] += g_replace.samples[g_replace.pos + 1];
		g_replace.pos += 2;
	}
}

static void hleAudioUpdate(u64 userdata, int cyclesLate) {
	// Schedule the next cycle first.  __AudioUpdate() may consume cycles.
	CoreTiming::ScheduleEvent(audioIntervalCycles - cyclesLate, eventAudioUpdate, 0);

	__AudioUpdate();
}

static void hleHostAudioUpdate(u64 userdata, int cyclesLate) {
	CoreTiming::ScheduleEvent(audioHostIntervalCycles - cyclesLate, eventHostAudioUpdate, 0);
}

void __AudioCPUMHzChange() {
	audioIntervalCycles = (int)(usToCycles(1000000ULL) * hwBlockSize / hwSampleRate);

	// Soon to be removed.
	audioHostIntervalCycles = (int)(usToCycles(1000000ULL) * 512 / hwSampleRate);
}

// The mixer's DMA is still playing out the last block it was handed, which had samples in it.
// A buffer arriving then doesn't restart the DMA or get read early: it waits for the next block.
static bool mixerDMABusy;

void __AudioInit() {
	mixerDMABusy = false;
	System_AudioResetStatCounters();
	mixFrequency = 44100;
	srcFrequency = 0;

	__AudioCPUMHzChange();

	eventAudioUpdate = CoreTiming::RegisterEvent("AudioUpdate", &hleAudioUpdate);
	eventHostAudioUpdate = CoreTiming::RegisterEvent("AudioUpdateHost", &hleHostAudioUpdate);

	CoreTiming::ScheduleEvent(audioIntervalCycles, eventAudioUpdate, 0);
	CoreTiming::ScheduleEvent(audioHostIntervalCycles, eventHostAudioUpdate, 0);
	for (u32 i = 0; i < PSP_AUDIO_CHANNEL_MAX; i++) {
		g_audioChans[i].index = i;
		g_audioChans[i].clear();
	}
	g_audioSRC.clear();
	__AudioRoutingInit();
	audioInputInited = false;

	mixBuffer = new s32[hwBlockSize * 2];
	clampedMixBuffer = new s16[hwBlockSize * 2];
	memset(mixBuffer, 0, hwBlockSize * 2 * sizeof(s32));

	// Re-check for a replace file for whichever game is running now.
	__AudioReplaceStop();
	g_replaceChecked = false;

	System_AudioClear();
}

void __AudioDoState(PointerWrap &p) {
	auto s = p.Section("sceAudio", 1, 5);
	if (!s)
		return;

	Do(p, eventAudioUpdate);
	CoreTiming::RestoreRegisterEvent(eventAudioUpdate, "AudioUpdate", &hleAudioUpdate);
	Do(p, eventHostAudioUpdate);
	CoreTiming::RestoreRegisterEvent(eventHostAudioUpdate, "AudioUpdateHost", &hleHostAudioUpdate);

	Do(p, mixFrequency);
	if (mixFrequency <= 0) {
		// The SRC mixer divides by it.
		mixFrequency = 44100;
	}
	if (s >= 2) {
		Do(p, srcFrequency);
	} else {
		// Assume that it was actually the SRC channel frequency.
		srcFrequency = mixFrequency;
		mixFrequency = 44100;
	}

	// Version 1 kept the whole mixed output queue here, and version 2 replaced it with an empty
	// "resampler" section that never held anything. Version 3 drops that too. Either way the
	// contents go in the bin: the backend is cleared and the game refills it within a block.
	if (s == 2) {
		auto resampler = p.Section("resampler", 1);
	} else if (s < 2) {
		FixedSizeQueue<s16, 512 * 16> outAudioQueue;
		outAudioQueue.DoState(p);
	}
	if (p.mode == p.MODE_READ) {
		System_AudioClear();
	}

	// Before v3 the SRC channel was a ninth entry in this array rather than its own thing, so
	// older states carry one extra record here.
	int chanCount = ARRAY_SIZE(g_audioChans);
	Do(p, chanCount);
	const int expected = s >= 3 ? (int)ARRAY_SIZE(g_audioChans) : (int)ARRAY_SIZE(g_audioChans) + 1;
	if (chanCount != expected) {
		ERROR_LOG(Log::sceAudio, "Savestate failure: different number of audio channels.");
		p.SetError(p.ERROR_FAILURE);
		return;
	}
	for (int i = 0; i < chanCount; ++i) {
		if (i < (int)ARRAY_SIZE(g_audioChans)) {
			g_audioChans[i].index = i;
			g_audioChans[i].DoState(p);
		} else {
			// The ninth entry is the SRC channel in its old shape. Its queued audio is the old
			// sample-ring format and can't be converted, but what reserve agreed on carries
			// over - throwing that away is what leaves Output2 unreserved after the load.
			AudioChannel old;
			old.index = i;
			old.DoState(p);
			if (p.mode == p.MODE_READ) {
				g_audioSRC.clear();
				g_audioSRC.reserved = old.reserved;
				g_audioSRC.sampleCount = old.sampleCount;
				g_audioSRC.leftVolume = old.leftVolume;
				g_audioSRC.rightVolume = old.rightVolume;
				g_audioSRC.format = old.format;
			}
		}
	}

	if (s >= 3) {
		g_audioSRC.DoState(p);
		__AudioRoutingDoState(p);
	}
	if (s >= 4) {
		Do(p, mixerDMABusy);
	} else {
		mixerDMABusy = false;
	}
	if (s >= 5) {
		Do(p, audioInputInited);
	} else {
		// A game that was already capturing had initialized it.
		audioInputInited = true;
	}
	// For older states the routing modes were read back once per channel, above.

	__AudioCPUMHzChange();
}

void __AudioShutdown() {
	delete [] mixBuffer;
	delete [] clampedMixBuffer;

	__AudioReplaceStop();
	mixBuffer = 0;
	for (u32 i = 0; i < PSP_AUDIO_CHANNEL_MAX; i++) {
		g_audioChans[i].index = i;
		g_audioChans[i].clear();
	}
	g_audioSRC.clear();

	if (g_Config.bDumpAudio) {
		__StopLogAudio();
	}
}

// The audio driver never copies a buffer on the way in. It stores the pointer, and its mixer
// thread reads 64 samples straight out of the game's memory every DMA block, walking
// sampleAddress forward until the buffer is spent. Everything below follows that shape; see
// docs/sceAudio.md for the behavior this is modelled on.

// Unity gain on the PSP is 0x8000. Accumulate at full width and clamp once at the end, the way
// the driver's 32-bit mix accumulator does, rather than clamping each channel separately.
// 64-bit because the SRC channel accepts volumes up to 0xFFFFF, which overflows a 32-bit
// product against a full-scale sample.
static inline int ApplyChannelVolume(int sample, int vol) {
	return (int)(((s64)sample * vol) >> 15);
}

// Set while __AudioUpdate is running, so a buffer accepted from inside it - the retry a parked
// thread gets when its predecessor finishes - doesn't try to start the DMA again.
static bool audioMixing;
// Set while that mixing is happening underneath a syscall rather than from the timing event.
static bool audioMixingInSyscall;

// Switching threads is fine from the timing event, but not from inside an output call: the
// syscall's return value is written after the call body runs, so a context switch here would
// put it in the wrong thread's registers. hleReSchedule defers to after the syscall instead.
static void __AudioReScheduleAfterWake() {
	if (audioMixingInSyscall) {
		hleReSchedule("audio drain");
	} else {
		__KernelReSchedule("audio drain");
	}
}

// Only channels 0-7. The SRC channel is on its own DMA that the mixer never touches, so the
// two start independently of each other. See mixerDMABusy for the block after the last one.
static bool __AudioAnyChannelPlaying() {
	for (const AudioChannel &chan : g_audioChans) {
		if (chan.sampleAddress != 0) {
			return true;
		}
	}
	return false;
}

// The driver starts the mixer's DMA the moment the first buffer arrives, and its mixer thread -
// which outranks whoever called - immediately fills a block from it. So the first 64 samples
// are gone before the output call has returned, and a channel reserved for exactly 64 samples
// is free again right away. Re-phasing the mix event to the buffer's arrival reproduces that
// and costs nothing: the interval, and so the sample rate, is unchanged.
static void __AudioStartMixerDMA() {
	if (audioMixing) {
		return;
	}
	// A mixer output is cheap - well under 10us - except for this one, which brings the DMA and
	// the codec up and costs over 100us on hardware.
	hleEatCycles(25000);
	CoreTiming::UnscheduleEvent(eventAudioUpdate, 0);
	audioMixingInSyscall = true;
	__AudioUpdate();
	audioMixingInSyscall = false;
	CoreTiming::ScheduleEvent(audioIntervalCycles, eventAudioUpdate, 0);
}

// The SRC channel's DMA also starts when its first buffer arrives, but it feeds the codec
// directly rather than going through the mixer, so nothing is read early - only the phase moves.
// Without this the buffer would retire somewhere in the next 1.5ms depending on where the mix
// event happened to be, and a game polling sceAudioOutput2GetRestSample would see a different
// answer every run. Only safe to do while no mixer channel is playing, since the two share one
// event here and the mixer's phase is the one that has samples riding on it.
static void __AudioStartSRCDMA() {
	if (audioMixing || __AudioAnyChannelPlaying()) {
		return;
	}
	CoreTiming::UnscheduleEvent(eventAudioUpdate, 0);
	CoreTiming::ScheduleEvent(audioIntervalCycles, eventAudioUpdate, 0);
}

// The mixer thread mixes one 64-sample block per DMA completion, and outranks the game's threads.
// A buffer handed over while the DMA is idle starts it, so the mixer wakes at once and mixes the
// first block before the caller runs again: that block is read now. Otherwise the first read is at
// the next DMA completion, up to a block (1.45ms) later, and comes from memory as it is then.
// Prince of Persia: Revelations relies on that: it outputs the same buffer over and over, and
// rewrites it with the next 1024 samples as soon as the blocking call returns. The start read at
// the handover was the previous contents, two clicks per buffer.
static void __AudioLatchFirstBlock(AudioPrefetch &prefetch, u32 samplePtr, u32 numSamples, bool mono, bool startsDMA) {
	if (startsDMA) {
		prefetch.Latch(samplePtr, numSamples, AudioPrefetch::MIXER_SAMPLES, mono);
	} else {
		prefetch.Clear();
	}
}

u32 __AudioEnqueue(AudioChannel &chan, u32 samplePtr, int leftVol, int rightVol) {
	if (!chan.reserved) {
		return SCE_ERROR_AUDIO_CHANNEL_NOT_INIT;
	}
	// One buffer slot per channel, with no queue behind it.
	if (chan.sampleAddress != 0) {
		return SCE_ERROR_AUDIO_CHANNEL_BUSY;
	}

	chan.remainingSamples = chan.sampleCount;
	if (leftVol >= 0) {
		chan.leftVolume = leftVol;
	}
	if (rightVol >= 0) {
		chan.rightVolume = rightVol;
	}
	// Handing over a buffer while nothing was playing is what starts the DMA.
	const bool startsDMA = samplePtr != 0 && !__AudioAnyChannelPlaying() && !mixerDMABusy;
	// A null pointer is accepted and leaves the channel idle, but still counts as a buffer's
	// worth of remaining samples - which is the one case where the two rest-length calls
	// disagree with each other.
	chan.sampleAddress = samplePtr;
	chan.bufferAddress = samplePtr;
	__AudioLatchFirstBlock(chan.prefetch, samplePtr, chan.sampleCount, chan.format == PSP_AUDIO_FORMAT_MONO, startsDMA);
	if (startsDMA) {
		__AudioStartMixerDMA();
	}
	return chan.sampleCount;
}

void __AudioEnqueueOneshot(AudioChannel &chan, u32 samplePtr, u32 sampleCount, u32 format, int leftVol, int rightVol) {
	// No reservation and no busy check - handing a channel a second one while the first is
	// still playing simply replaces it. sampleCount deliberately stays zero on the channel,
	// which is what lets it go back to being free once the buffer runs out.
	chan.format = format;
	chan.leftVolume = leftVol;
	chan.rightVolume = rightVol;
	chan.remainingSamples = sampleCount;

	const bool startsDMA = samplePtr != 0 && !__AudioAnyChannelPlaying() && !mixerDMABusy;
	chan.sampleAddress = samplePtr;
	chan.bufferAddress = samplePtr;
	__AudioLatchFirstBlock(chan.prefetch, samplePtr, sampleCount, format == PSP_AUDIO_FORMAT_MONO, startsDMA);
	if (startsDMA) {
		__AudioStartMixerDMA();
	}
}

u32 __AudioEnqueueBlocking(AudioChannel &chan, u32 samplePtr, int leftVol, int rightVol) {
	u32 result = __AudioEnqueue(chan, samplePtr, leftVol, rightVol);
	if (result != SCE_ERROR_AUDIO_CHANNEL_BUSY) {
		return result;
	}

	// The driver keeps a single "a thread is waiting" flag per channel, so the second thread
	// to arrive is turned away rather than lining up behind the first. A game that runs a
	// movie thread and a sound-effect thread over one channel depends on being told this -
	// blocking it instead makes the two take turns and halves the movie's audio rate.
	if (chan.waitingThread != 0) {
		return SCE_ERROR_AUDIO_CHANNEL_BUSY;
	}
	// The event flag wait fails at once with interrupts or dispatch disabled, or inside an
	// interrupt. The driver returns that error without clearing the waiting flag it set, which
	// leaves the channel busy for good (audio.prx, sceAudioOutputBlocking). That's deliberately not
	// emulated: whether the channel was busy at that moment is timing, and a small difference in
	// ours would drop a channel for the rest of the game where hardware wouldn't.
	if (__IsInInterrupt() || !__KernelIsDispatchEnabled()) {
		return __IsInInterrupt() ? SCE_KERNEL_ERROR_ILLEGAL_CONTEXT : SCE_KERNEL_ERROR_CAN_NOT_WAIT;
	}

	chan.waitingThread = __KernelGetCurThread();
	chan.waitingAddress = samplePtr;
	chan.waitingLeftVolume = leftVol;
	chan.waitingRightVolume = rightVol;
	// __AudioChannelFinished retries the enqueue and supplies the real return value.
	__KernelWaitCurThread(WAITTYPE_AUDIOCHANNEL, (SceUID)chan.index + 1, chan.sampleCount, 0, false, "blocking audio");
	return chan.sampleCount;
}

// The buffer ran out - the driver's mixer would set this channel's bit in its event flag here.
static bool __AudioChannelFinished(AudioChannel &chan) {
	chan.sampleAddress = 0;
	chan.remainingSamples = 0;
	if (chan.waitingThread == 0) {
		return false;
	}

	const SceUID threadID = chan.waitingThread;
	chan.waitingThread = 0;

	u32 error;
	if (__KernelGetWaitID(threadID, WAITTYPE_AUDIOCHANNEL, error) == 0) {
		// It stopped waiting on its own - deleted, or the wait was cancelled.
		return false;
	}

	__KernelResumeThreadFromWait(threadID, __AudioEnqueue(chan, chan.waitingAddress, chan.waitingLeftVolume, chan.waitingRightVolume));
	return true;
}

// Measured on hardware with tests/audio/blocking/overhead. Every SRC output ends up querying
// the codec, which costs upwards of 100us, whether it armed a buffer, found the channel
// unreserved, or did nothing at all. The one shortcut is a channel with both descriptors
// already armed, which lands in the 30-100us range instead.
int __AudioSRCCallCycles(const AudioSRCChannel &chan) {
	return chan.Full() ? 10000 : 25000;
}

// The SRC DMA transfers ahead of the audio being heard (a descriptor retires about 100us before
// its last sample plays), so by the time a game is woken for the next buffer, the start of the one
// now playing is already out of memory. Games that mix in software can rely on that, writing a few
// samples past the end of the buffer they refill, onto the start of the other one, which is
// playing. The mixer channels are read ahead only when a buffer starts the DMA, see
// __AudioLatchFirstBlock.
void AudioPrefetch::Latch(u32 address, u32 numSamples, u32 maxSamples, bool mono) {
	count = 0;
	const u32 stride = mono ? 2 : 4;
	const u32 n = std::min(std::min(numSamples, maxSamples), MIXER_SAMPLES);
	if (address == 0 || !Memory::IsValidRange(address, n * stride)) {
		return;
	}
	const s16_le *src = (const s16_le *)Memory::GetPointerUnchecked(address);
	for (u32 s = 0; s < n; s++) {
		samples[s * 2] = mono ? src[s] : src[s * 2];
		samples[s * 2 + 1] = mono ? src[s] : src[s * 2 + 1];
	}
	count = n;
}

static void __AudioSRCPrefetch(AudioSRCChannel &chan) {
	if (chan.bufferCount == 0) {
		chan.prefetch.Clear();
		return;
	}
	chan.prefetch.Latch(chan.buffers[0].address, chan.buffers[0].samples, AudioPrefetch::SRC_SAMPLES, chan.format == PSP_AUDIO_FORMAT_MONO);
}

// Reads one sample of a pending buffer, from the prefetch if the DMA has already taken it.
static bool __AudioSRCReadSample(const AudioSRCChannel &chan, int bufIndex, u32 index, int &l, int &r) {
	if (bufIndex == 0 && index < chan.prefetch.count) {
		l = chan.prefetch.samples[index * 2];
		r = chan.prefetch.samples[index * 2 + 1];
		return true;
	}
	const bool mono = chan.format == PSP_AUDIO_FORMAT_MONO;
	const u32 stride = mono ? 2 : 4;
	const u32 addr = chan.buffers[bufIndex].address + index * stride;
	if (chan.buffers[bufIndex].address == 0 || !Memory::IsValidRange(addr, stride)) {
		return false;
	}
	const s16_le *src = (const s16_le *)Memory::GetPointerUnchecked(addr);
	l = src[0];
	r = mono ? l : src[1];
	return true;
}

u32 __AudioSRCEnqueueBlocking(AudioSRCChannel &chan, u32 samplePtr, int vol) {
	if (!chan.reserved) {
		return SCE_ERROR_AUDIO_CHANNEL_NOT_RESERVED;
	}
	// Two DMA descriptors, so two buffers fit. The third caller is refused outright - unlike
	// the mixer channels it does not even get the chance to wait for a slot.
	if (chan.Full()) {
		return SCE_ERROR_AUDIO_CHANNEL_BUSY;
	}

	u32 result = 0;
	if (samplePtr != 0) {
		// The volume rides along with a buffer, so a null pointer leaves it alone. A negative
		// one means the same thing.
		if (vol >= 0) {
			chan.leftVolume = vol;
			chan.rightVolume = vol;
		}
		const bool wasIdle = chan.bufferCount == 0;
		if (wasIdle) {
			// Starting the DMA signals a completion by itself, which is why the first
			// output after an idle stretch returns without blocking.
			chan.completion = true;
			chan.playedSamples = 0;
			chan.frac = 0;
		}
		chan.buffers[chan.bufferCount].address = samplePtr;
		chan.buffers[chan.bufferCount].samples = chan.sampleCount;
		chan.bufferCount++;
		result = chan.sampleCount;
		if (wasIdle) {
			__AudioSRCPrefetch(chan);
			__AudioStartSRCDMA();
		}
	} else if (chan.bufferCount == 0) {
		// Nothing playing and nothing handed over, so there is no completion to wait for.
		return 0;
	}

	// The event flag wait refuses before looking at the flag, so even a completion that's
	// already there isn't taken - the buffer stays armed and the error comes back.
	if (__IsInInterrupt()) {
		return SCE_KERNEL_ERROR_ILLEGAL_CONTEXT;
	}
	if (!__KernelIsDispatchEnabled()) {
		return SCE_KERNEL_ERROR_CAN_NOT_WAIT;
	}
	if (chan.completion) {
		chan.completion = false;
		return result;
	}

	chan.waitingThreads.push_back(__KernelGetCurThread());
	__KernelWaitCurThread(WAITTYPE_AUDIOCHANNEL, PSP_AUDIO_SRC_WAIT_ID, result, 0, false, "blocking audio");
	return result;
}

void __AudioSRCSignal(AudioSRCChannel &chan) {
	chan.completion = true;
}

// One of the two SRC buffers finished playing.
static bool __AudioSRCCompleted(AudioSRCChannel &chan) {
	// Threads that gave up on their own are dropped rather than counted as woken, so a
	// completion is never spent on one - the next real waiter, or the flag, gets it.
	while (!chan.waitingThreads.empty()) {
		const SceUID threadID = chan.waitingThreads.front();
		chan.waitingThreads.erase(chan.waitingThreads.begin());

		u32 error;
		if (__KernelGetWaitID(threadID, WAITTYPE_AUDIOCHANNEL, error) != 0) {
			__KernelResumeThreadFromWait(threadID, __KernelGetWaitValue(threadID, error));
			return true;
		}
	}

	// Nobody is listening, so the completion sits there for the next caller to consume.
	chan.completion = true;
	return false;
}

void __AudioWakeThreads(AudioSRCChannel &chan, int result) {
	bool woke = false;
	for (SceUID threadID : chan.waitingThreads) {
		u32 error;
		if (__KernelGetWaitID(threadID, WAITTYPE_AUDIOCHANNEL, error) != 0) {
			__KernelResumeThreadFromWait(threadID, result);
			woke = true;
		}
	}
	chan.waitingThreads.clear();

	if (woke) {
		// Only ever called from one of the release calls, so always inside a syscall.
		hleReSchedule("audio drain");
	}
}

void __AudioSetOutputFrequency(int freq) {
	if (freq != 44100) {
		WARN_LOG_REPORT(Log::sceAudio, "Switching audio frequency to %i", freq);
	} else {
		DEBUG_LOG(Log::sceAudio, "Switching audio frequency to %i", freq);
	}
	mixFrequency = freq;
}

void __AudioSetSRCFrequency(int freq) {
	srcFrequency = freq;
}

// Mixes one block from a mixer channel, reading straight out of the game's buffer.
// Feeds the raw samples a channel is about to mix (before channel volume) into its track fingerprint.
static void AudioFingerprintFeed(const AudioChannel &chan, const s16_le *src, u32 played, u32 count, bool mono) {
	const int idx = (int)chan.index;
	if (idx < 0 || idx >= PSP_AUDIO_CHANNEL_MAX)
		return;
	if ((int)g_fp.size() != PSP_AUDIO_CHANNEL_MAX)
		g_fp.assign(PSP_AUDIO_CHANNEL_MAX, ChannelFingerprint());
	ChannelFingerprint &f = g_fp[idx];

	s16 l[hwBlockSize], rr[hwBlockSize];
	bool audible = false;
	for (u32 s = 0; s < count; s++) {
		if (played + s < chan.prefetch.count) {
			l[s] = chan.prefetch.samples[(played + s) * 2];
			rr[s] = chan.prefetch.samples[(played + s) * 2 + 1];
		} else if (mono) {
			l[s] = rr[s] = src[s];
		} else {
			l[s] = src[s * 2];
			rr[s] = src[s * 2 + 1];
		}
		if (l[s] != 0 || rr[s] != 0)
			audible = true;
	}
	if (!audible)
		return;

	const bool newTrack = !f.seen || (u32)(g_audioBlockNo - f.lastAudible) > (u32)kReplaceHoldBlocks;
	f.lastAudible = g_audioBlockNo;
	if (newTrack) {
		const u32 gen = f.generation + 1;
		f = ChannelFingerprint();
		f.generation = gen;
		f.seen = true;
		f.lastAudible = g_audioBlockNo;
	}
	if (f.done)
		return;
	f.blocks++;
	for (u32 s = 0; s < count && f.frames < kFingerprintFrames; s++) {
		if (l[s] == 0 && rr[s] == 0)
			continue;
		const u16 a = (u16)l[s], b = (u16)rr[s];
		const u8 bytes[4] = { (u8)(a & 0xFF), (u8)(a >> 8), (u8)(b & 0xFF), (u8)(b >> 8) };
		for (u8 by : bytes) {
			f.hash ^= by;
			f.hash *= 0x100000001b3ULL;
		}
		f.frames++;
	}
	if (f.frames >= kFingerprintFrames || f.blocks >= kFingerprintMaxBlocks) {
		f.id = (u32)(f.hash ^ (f.hash >> 32));
		if (f.id == 0)
			f.id = 1;
		f.done = true;
	}
}

static bool __AudioMixChannel(AudioChannel &chan) {
	if (chan.sampleAddress == 0) {
		// Idle, or holding the remaining count from a null-pointer output.
		return false;
	}
	if (chan.remainingSamples == 0) {
		// Can't happen from the API, since a channel is never reserved for zero samples, but a
		// savestate could say otherwise - and left alone the channel would read as busy for
		// ever, which is silence the game can't recover from.
		return __AudioChannelFinished(chan);
	}

	const u32 count = std::min(chan.remainingSamples, (u32)hwBlockSize);
	const bool mono = chan.format == PSP_AUDIO_FORMAT_MONO;
	const u32 stride = mono ? 2 : 4;

	// The samples are consumed either way; muting only drops them on the floor.
	if (!chan.mute && Memory::IsValidRange(chan.sampleAddress, count * stride)) {
		const s16_le *src = (const s16_le *)Memory::GetPointerUnchecked(chan.sampleAddress);
		const int leftVol = chan.leftVolume;
		const int rightVol = chan.rightVolume;
		// The start of the buffer was read when it became current.
		u32 s = 0;
		const u32 played = (chan.sampleAddress - chan.bufferAddress) / stride;
		if (g_replaceSrcAny || m_logAudio)
			AudioFingerprintFeed(chan, src, played, count, mono);
		for (; s < count && played + s < chan.prefetch.count; s++) {
			mixBuffer[s * 2] += ApplyChannelVolume(chan.prefetch.samples[(played + s) * 2], leftVol);
			mixBuffer[s * 2 + 1] += ApplyChannelVolume(chan.prefetch.samples[(played + s) * 2 + 1], rightVol);
		}
		if (mono) {
			// A mono channel reads the same sample into both sides, which is how the
			// hardware expands it - there is no separate mono path in the mixer.
			for (; s < count; s++) {
				const s16 sample = src[s];
				mixBuffer[s * 2] += ApplyChannelVolume(sample, leftVol);
				mixBuffer[s * 2 + 1] += ApplyChannelVolume(sample, rightVol);
			}
		} else {
			for (; s < count; s++) {
				mixBuffer[s * 2] += ApplyChannelVolume(src[s * 2], leftVol);
				mixBuffer[s * 2 + 1] += ApplyChannelVolume(src[s * 2 + 1], rightVol);
			}
		}
	}

	chan.sampleAddress += count * stride;
	chan.remainingSamples -= count;
	if (chan.remainingSamples == 0) {
		return __AudioChannelFinished(chan);
	}
	return false;
}

// Channel 8 never reaches the mixer on hardware - the DMA feeds the codec directly and the
// codec resamples. Model that as a read straight through the pending buffers at the ratio
// between the reserved frequency and the output rate.
static bool __AudioMixSRC(AudioSRCChannel &chan) {
	if (chan.bufferCount == 0) {
		return false;
	}

	// Zero means "whatever the output is running at", so no conversion.
	const int inRate = srcFrequency != 0 ? srcFrequency : mixFrequency;
	const u32 ratio = (u32)(((u64)(u32)inRate << 16) / (u32)mixFrequency);
	// At the output rate the fraction never moves off zero, so there is nothing to interpolate.
	const bool resampling = ratio != 0x10000;
	const int leftVol = chan.leftVolume;
	const int rightVol = chan.rightVolume;

	bool woke = false;
	for (int out = 0; out < hwBlockSize; out++) {
		if (chan.bufferCount == 0) {
			// Underrun. The rest of the block stays silent, like a descriptor the game
			// never got around to arming.
			break;
		}

		int l0, r0;
		if (!chan.mute && __AudioSRCReadSample(chan, 0, chan.playedSamples, l0, r0)) {
			int l1 = l0;
			int r1 = r0;
			if (resampling) {
				// Interpolate against the sample after this one. At the end of a buffer that
				// is the start of the next, since the codec reads the two descriptors as one
				// unbroken stream - holding the last sample instead would tick at every join.
				if (chan.playedSamples + 1 < chan.buffers[0].samples) {
					__AudioSRCReadSample(chan, 0, chan.playedSamples + 1, l1, r1);
				} else if (chan.bufferCount > 1) {
					__AudioSRCReadSample(chan, 1, 0, l1, r1);
				}
			}
			// 15 bits of fraction, not 16 - a full 16 would overflow the product against a
			// full-scale difference.
			const int frac = (int)(chan.frac >> 1);
			mixBuffer[out * 2] += ApplyChannelVolume(l0 + (((l1 - l0) * frac) >> 15), leftVol);
			mixBuffer[out * 2 + 1] += ApplyChannelVolume(r0 + (((r1 - r0) * frac) >> 15), rightVol);
		}

		chan.frac += ratio;
		u32 step = chan.frac >> 16;
		chan.frac &= 0xFFFF;
		while (step > 0 && chan.bufferCount > 0) {
			const u32 take = std::min(step, chan.buffers[0].samples - chan.playedSamples);
			chan.playedSamples += take;
			step -= take;
			if (chan.playedSamples >= chan.buffers[0].samples) {
				chan.buffers[0] = chan.buffers[1];
				chan.bufferCount--;
				chan.playedSamples = 0;
				__AudioSRCPrefetch(chan);
				woke |= __AudioSRCCompleted(chan);
			}
		}
	}
	return woke;
}

// Mix samples from the various audio channels into a single sample queue, managed by the backend implementation.
void __AudioUpdate(bool resetRecording) {
	// AUDIO throttle doesn't really work on the PSP since the mixing intervals are so closely tied
	// to the CPU. Much better to throttle the frame rate on frame display and just throw away audio
	// if the buffer somehow gets full.
	memset(mixBuffer, 0, hwBlockSize * 2 * sizeof(s32));

	audioMixing = true;
	mixerDMABusy = __AudioAnyChannelPlaying();
	bool woke = false;
	g_audioBlockNo++;
	const bool diag = m_logAudio;
	const bool srcReplace = g_replaceSrcAny;
	const bool snap = diag || srcReplace;
	s32 diagBefore[hwBlockSize * 2];
	int diagSource = 0;
	for (AudioChannel &chan : g_audioChans) {
		if (snap)
			memcpy(diagBefore, mixBuffer, sizeof(diagBefore));
		// Deliberately not gated on `reserved`: sceAudioChRelease only clears the
		// reservation, and a buffer already in flight keeps playing out.
		woke |= __AudioMixChannel(chan);
		if (diag)
			DiagAccumulate(diagSource, diagBefore);
		if (srcReplace)
			ApplySourceReplace(diagSource, diagBefore);
		diagSource++;
	}
	if (snap)
		memcpy(diagBefore, mixBuffer, sizeof(diagBefore));
	woke |= __AudioMixSRC(g_audioSRC);
	if (diag)
		DiagAccumulate(PSP_AUDIO_CHANNEL_MAX, diagBefore);
	if (srcReplace)
		ApplySourceReplace(PSP_AUDIO_CHANNEL_MAX, diagBefore);
	// What the ME played through the audio block (the PS1 emulator's sound).
	if (MeCore::g_meState) {
		if (snap)
			memcpy(diagBefore, mixBuffer, sizeof(diagBefore));
		MeMMIO::AudioMix(mixBuffer, hwBlockSize);
		if (diag)
			DiagAccumulate(PSP_AUDIO_CHANNEL_MAX + 1, diagBefore);
		if (srcReplace)
			ApplySourceReplace(PSP_AUDIO_CHANNEL_MAX + 1, diagBefore);
	}
	if (diag)
		DiagBlockDone();
	audioMixing = false;

	if (!g_replaceChecked) {
		g_replaceChecked = true;
		LoadReplaceForGame();
		LoadSourceReplacesForGame();
	}
	if (g_replace.active) {
		MixReplaceAudio();
	}

	if (g_Config.bEnableSound) {
		float multiplier = Volume100ToMultiplier(std::clamp(g_Config.iGameVolume, 0, VOLUMEHI_FULL));
		if (PSP_CoreParameter().fpsLimit != FPSLimit::NORMAL || PSP_CoreParameter().fastForward) {
			if (g_Config.iAltSpeedVolume != -1) {
				// Multiply in the alt speed volume instead of replacing like before.
				multiplier *= Volume100ToMultiplier(g_Config.iAltSpeedVolume);
			}
		}

		System_AudioPushSamples(mixBuffer, hwBlockSize, multiplier);

		if (g_Config.bSaveLoadResetsAVdumping && resetRecording) {
			__StopLogAudio();
			std::string discID = g_paramSFO.GetDiscID();
			Path audio_file_name = GetSysDirectory(DIRECTORY_AUDIO) / StringFromFormat("%s_%s.wav", discID.c_str(), KernelTimeNowFormatted().c_str()).c_str();
			INFO_LOG(Log::Common, "Restarted audio recording to: %s", audio_file_name.c_str());
			if (!File::Exists(GetSysDirectory(DIRECTORY_AUDIO)))
				File::CreateDir(GetSysDirectory(DIRECTORY_AUDIO));
			File::CreateEmptyFile(audio_file_name);
			__StartLogAudio(audio_file_name);
		}
		if (!m_logAudio) {
			if (g_Config.bDumpAudio) {
				// Use gameID_EmulatedTimestamp for filename
				std::string discID = g_paramSFO.GetDiscID();
				Path audio_file_name = GetSysDirectory(DIRECTORY_AUDIO) / StringFromFormat("%s_%s.wav", discID.c_str(), KernelTimeNowFormatted().c_str());
				INFO_LOG(Log::Common,"Recording audio to: %s", audio_file_name.c_str());
				// Create the path just in case it doesn't exist
				if (!File::Exists(GetSysDirectory(DIRECTORY_AUDIO)))
					File::CreateDir(GetSysDirectory(DIRECTORY_AUDIO));
				File::CreateEmptyFile(audio_file_name);
				__StartLogAudio(audio_file_name);
			}
		} else {
			if (g_Config.bDumpAudio) {
				for (int i = 0; i < hwBlockSize * 2; i++) {
					clampedMixBuffer[i] = clamp_s16(mixBuffer[i]);
				}
				g_wave_writer.AddStereoSamples(clampedMixBuffer, hwBlockSize);
			} else {
				__StopLogAudio();
			}
		}
	}

	// Only once the block is out. Rescheduling runs any due events, and when this tick was late
	// that includes the next one, which would mix over mixBuffer before it was pushed - playing
	// the next block twice and dropping this one.
	if (woke) {
		__AudioReScheduleAfterWake();
	}
}

void __StartLogAudio(const Path& filename) {
	if (!m_logAudio) {
		if (!g_wave_writer.Start(filename, 44100)) {
			// Start() logs the reason. Leave m_logAudio false, or every mixed block from here on
			// would hand samples to a closed file - and turn the setting off too, since otherwise
			// the caller below retries this (creating the file, opening it) once per block.
			ERROR_LOG(Log::sceAudio, "Failed to start audio logging, disabling it");
			g_Config.bDumpAudio = false;
			return;
		}
		m_logAudio = true;
		DiagReset(filename);
		g_wave_writer.SetSkipSilence(false);
		NOTICE_LOG(Log::sceAudio, "Starting Audio logging");
	} else {
		WARN_LOG(Log::sceAudio, "Audio logging has already been started");
	}
}

void __StopLogAudio() {
	if (m_logAudio)	{
		DiagWrite();
		g_diag.writers.clear();  // Closes and finalizes every per-channel WAV.
		m_logAudio = false;
		g_wave_writer.Stop();
		NOTICE_LOG(Log::sceAudio, "Stopping Audio logging");
	} else {
		WARN_LOG(Log::sceAudio, "Audio logging has already been stopped");
	}
}

void WAVDump::Reset() {
	__AudioUpdate(true);
}

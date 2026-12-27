#pragma once
// ===== 計算に使った CPU 時間と、コアの固定(speed_bench.cpp が使う)=====
// - 時計の時間ではなく、そのスレッドが実際に計算していた時間を測る。ほかの処理に CPU を譲っていた時間は入らない。
//   GetThreadTimes の刻みは約 16 ミリ秒と粗いので、QueryThreadCycleTime(サイクル数)で測り、後で秒に直す。
// - 速いコア(P コア)と省電力のコア(E コア)が混ざった CPU では、どちらで動いたかで時間が大きく変わる。
//   スレッドごとに速いコアの 1 つへ固定し、比べるモデルを同じコアで動かす。
// common.hpp の using namespace std と windows.h の名前がぶつからないように、common.hpp より先に include すること。
#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#ifndef NOMINMAX
#define NOMINMAX
#endif
#define SIZE YON_WIN_SIZE   // common.hpp の SIZE(盤の 1 辺)とぶつかるので、windows.h の型 SIZE は別の名前にする
#include <windows.h>
#undef SIZE
#else
#include <ctime>
#endif
#include <vector>

namespace cpuclock {
#ifdef _WIN32
// いちばん速い種類のコアの、論理プロセッサの番号(物理コアごとに 1 つ)。分からなければ空
inline std::vector<int> fast_cores()
{
	std::vector<int> out;
	DWORD len = 0;
	GetLogicalProcessorInformationEx(RelationProcessorCore, nullptr, &len);
	if(!len) return out;
	std::vector<char> buf(len);
	if(!GetLogicalProcessorInformationEx(RelationProcessorCore, (PSYSTEM_LOGICAL_PROCESSOR_INFORMATION_EX)buf.data(), &len)) return out;
	int best = -1;
	for(int pass = 0; pass < 2; pass++)
		for(DWORD p = 0; p < len; )
		{
			const auto* e = (PSYSTEM_LOGICAL_PROCESSOR_INFORMATION_EX)(buf.data() + p);
			p += e->Size;
			if(e->Processor.GroupMask[0].Group != 0) continue;
			const int c = e->Processor.EfficiencyClass;
			if(pass == 0) { if(c > best) best = c; }
			else if(c == best) for(int i = 0; i < 64; i++) if(e->Processor.GroupMask[0].Mask >> i & 1) { out.push_back(i); break; }
		}
	return out;
}
inline bool pin(int cpu) { return SetThreadAffinityMask(GetCurrentThread(), (DWORD_PTR)1 << cpu) != 0; }
inline unsigned long long cycles() { ULONG64 c = 0; QueryThreadCycleTime(GetCurrentThread(), &c); return c; }
inline double thread_sec()
{
	FILETIME a, b, k, u;
	if(!GetThreadTimes(GetCurrentThread(), &a, &b, &k, &u)) return 0;
	return ((double)((unsigned long long)k.dwHighDateTime << 32 | k.dwLowDateTime) + (double)((unsigned long long)u.dwHighDateTime << 32 | u.dwLowDateTime)) * 1e-7;
}
#else
inline std::vector<int> fast_cores() { return {}; }
inline bool pin(int) { return false; }
inline double thread_sec() { timespec t; clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t); return t.tv_sec + t.tv_nsec * 1e-9; }
inline unsigned long long cycles() { return (unsigned long long)(thread_sec() * 1e9); }
#endif
}

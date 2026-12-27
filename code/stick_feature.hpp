#pragma once
// =============================================================================
//  stick_feature.hpp : 棒(16 本)の番号。評価関数 plane_US_stick / plane_US_stick_NN が使う
//
//  面(plane_feature.hpp)は、1 枚の面の中の筋しか見ない。棒の番号は、76 本の筋の全部(x 面・y 面・斜めの面・立体の対角線)から作るので、
//  違う面の筋が同じマスで出会うことを表せる。
//  探索(evaluate_stick.hpp)・重みファイル(eval_weights_stick.hpp)が、すべてこの定義を使う。
//
// ■ マスの強さ(空きマスごと、自分と相手のそれぞれ)
//     3 = リーチ(そこに置けば 4 つ並ぶ)
//     2 = その色の石だけが 2 つある筋が 2 本以上通る
//     1 = 同じ筋が 1 本だけ通る
//     0 = どれでもない
//   「自」= Me = 次に打つ側。相手の石が混ざった筋と、石が 1 つだけの筋は数えない。
//
// ■ 棒の番号(0..209714)
//     番号 = 棒の種類 × 69905 + CODE_OFS[高さ] + Σ (k = 0 が一番下の空きマス) (自の強さ × 4 + 相手の強さ) × 16^k
//     棒の種類 = 0 角(4 本)/ 1 辺(8 本)/ 2 中央(4 本)。埋まったマスは高さだけを使い、石の色は見ない(色は面の表が見ている)。
//
// ■ リーチだけの番号(0..1022)
//     番号 = 棒の種類 × 341 + REACH_OFS[高さ] + Σ (自のリーチ × 2 + 相手のリーチ) × 4^k
//     棒の番号から REACH_OF で引ける。手数の区分(5 手ごと)と組にして使う。
//
//  盤を回しても裏返しても、棒の種類は変わらず、番号の集まりも変わらない。
// =============================================================================
#include "board.hpp"
#include <array>
#include <cstdint>
#if defined(__AVX2__)
#include <immintrin.h>
#endif

namespace stick_feat
{
	inline constexpr int NUM_STICK = 16, NUM_KIND = 3;
	inline constexpr int NUM_CODE = 69905, NUM_IDX = NUM_KIND * NUM_CODE;                 // 1 + 16 + 256 + 4096 + 65536 = 69,905
	inline constexpr int NUM_REACH_CODE = 341, NUM_REACH_IDX = NUM_KIND * NUM_REACH_CODE; // 1 + 4 + 16 + 64 + 256 = 341
	inline constexpr int CODE_OFS[5]  = {0, 65536, 69632, 69888, 69904};                   // 高さ h の先頭(16^(4 - h) 個ずつ)
	inline constexpr int REACH_OFS[5] = {0, 256, 320, 336, 340};                           // 同上(4^(4 - h) 個ずつ)
	inline constexpr int NUM_BAND = 12;                                                    // 手数の区分(turn 5 手ごと)
	inline constexpr int band(const int turn) { return turn / 5 < NUM_BAND ? turn / 5 : NUM_BAND - 1; }

	// 棒 s(= x + 4y)の種類
	inline constexpr int kind(const int s)
	{
		const int x = s % 4, y = s / 4, edge = (x == 0 || x == 3) + (y == 0 || y == 3);
		return 2 - edge;
	}

	// 定義どおりの計算(検証用。AVX2 が無いときは探索でも使う)
	inline void indices_naive(const unsigned long long Me, const unsigned long long You, uint32_t out[NUM_STICK])
	{
		const unsigned long long occ = Me | You;
		int two[2][64] = {};
		bool reach[2][64] = {};
		for (int i = 0; i < LINES_NUM; i++)
		{
			const int m = __builtin_popcountll(LINES[i] & Me), y = __builtin_popcountll(LINES[i] & You);
			if ((m && y) || m + y < 2) continue;
			for (unsigned long long e = LINES[i] & ~occ; e; e &= e - 1)
			{
				const int sq = __builtin_ctzll(e);
				if (m + y == 3) reach[y > 0][sq] = true; else two[y > 0][sq]++;
			}
		}
		const auto strength = [&](int who, int sq) { return reach[who][sq] ? 3 : min(two[who][sq], 2); };
		for (int s = 0; s < NUM_STICK; s++)
		{
			int h = 0, code = 0;
			while (h < 4 && (occ >> (s + 16 * h) & 1)) h++;
			for (int z = 3; z >= h; z--) code = code * 16 + strength(0, s + 16 * z) * 4 + strength(1, s + 16 * z);
			out[s] = (uint32_t)(kind(s) * NUM_CODE + CODE_OFS[h] + code);
		}
	}

	// 棒の番号 1 つを、種類・高さ・空きマスごとの (自の強さ × 4 + 相手の強さ) に戻す。cell[k] は下から k 番目の空きマス。返り値 = 空きマスの数
	inline int decode(const int idx, int& k, int& h, int cell[4])
	{
		k = idx / NUM_CODE;
		int c = idx % NUM_CODE;
		h = 0;
		while (h < 4 && c >= CODE_OFS[h + 1]) h++;
		c -= CODE_OFS[h];
		for (int i = 0; i < 4 - h; i++, c /= 16) cell[i] = c % 16;
		return 4 - h;
	}
	inline int reach_index(const int idx)
	{
		int k, h, cell[4], v = 0;
		for (int i = decode(idx, k, h, cell) - 1; i >= 0; i--) v = v * 4 + (cell[i] / 4 == 3) * 2 + (cell[i] % 4 == 3);
		return k * NUM_REACH_CODE + REACH_OFS[h] + v;
	}

#if defined(__AVX2__)
	// 8 ビットを 8 バイトに広げる表(棒の高さ = 段ごとの石の有無の和、を 8 本ずつ数えるため)
	inline constexpr auto SPREAD = [] {
		std::array<unsigned long long, 256> t{};
		for (int b = 0; b < 256; b++) for (int i = 0; i < 8; i++) if (b >> i & 1) t[b] |= 1uLL << (8 * i);
		return t;
	}();
	inline constexpr auto KIND_OFS = [] {
		std::array<uint32_t, NUM_STICK> t{};
		for (int s = 0; s < NUM_STICK; s++) t[s] = (uint32_t)(kind(s) * NUM_CODE);
		return t;
	}();

	// 速い計算。rMe / rYou = Board::reach(Me) / Board::reach(You)(探索が持っている値)。結果は indices_naive と同じ
	inline void indices(const unsigned long long Me, const unsigned long long You, const unsigned long long rMe, const unsigned long long rYou, uint32_t out[NUM_STICK])
	{
		// 1. 「その色の石だけが 2 つ」の筋の空きマスを集める: o = 1 本以上、t = 2 本以上
		const __m256i a = _mm256_set1_epi64x((long long)Me), b = _mm256_set1_epi64x((long long)You), z = _mm256_setzero_si256(), m1 = _mm256_set1_epi64x(-1);
		__m256i oa = z, ta = z, ob = z, tb = z;
		static_assert(LINES_NUM == 76, "76 lines");
		for (int i = 0; i < LINES_NUM; i += 4)
		{
			const __m256i L = _mm256_loadu_si256((const __m256i*)(&LINES[i]));
			const __m256i no_a = _mm256_cmpeq_epi64(_mm256_and_si256(L, a), z), no_b = _mm256_cmpeq_epi64(_mm256_and_si256(L, b), z);
			const __m256i ra = _mm256_andnot_si256(a, L), rb = _mm256_andnot_si256(b, L);              // 筋の残りのマス
			const __m256i a1 = _mm256_and_si256(ra, _mm256_add_epi64(ra, m1)), b1 = _mm256_and_si256(rb, _mm256_add_epi64(rb, m1));   // 1 つ消す
			const __m256i a2 = _mm256_and_si256(a1, _mm256_add_epi64(a1, m1)), b2 = _mm256_and_si256(b1, _mm256_add_epi64(b1, m1));   // 2 つ消す
			const __m256i sa = _mm256_and_si256(_mm256_andnot_si256(_mm256_cmpeq_epi64(a1, z), _mm256_cmpeq_epi64(a2, z)), _mm256_and_si256(no_b, ra));   // 残りがちょうど 2
			const __m256i sb = _mm256_and_si256(_mm256_andnot_si256(_mm256_cmpeq_epi64(b1, z), _mm256_cmpeq_epi64(b2, z)), _mm256_and_si256(no_a, rb));
			ta = _mm256_or_si256(ta, _mm256_and_si256(oa, sa)); oa = _mm256_or_si256(oa, sa);
			tb = _mm256_or_si256(tb, _mm256_and_si256(ob, sb)); ob = _mm256_or_si256(ob, sb);
		}
		const auto merge = [](const __m256i o, const __m256i t, unsigned long long& ro, unsigned long long& rt) {   // 4 レーンをまとめる
			const __m128i o0 = _mm256_castsi256_si128(o), o1 = _mm256_extracti128_si256(o, 1), t0 = _mm_or_si128(_mm256_castsi256_si128(t), _mm256_extracti128_si256(t, 1));
			const __m128i oo = _mm_or_si128(o0, o1), tt = _mm_or_si128(t0, _mm_and_si128(o0, o1)), oh = _mm_unpackhi_epi64(oo, oo);
			ro = (unsigned long long)_mm_cvtsi128_si64(_mm_or_si128(oo, oh));
			rt = (unsigned long long)_mm_cvtsi128_si64(_mm_or_si128(_mm_or_si128(tt, _mm_unpackhi_epi64(tt, tt)), _mm_and_si128(oo, oh)));
		};
		unsigned long long o1, t1, o2, t2;
		merge(oa, ta, o1, t1);
		merge(ob, tb, o2, t2);

		// 2. 強さを 2 ビットずつのビット盤 4 枚にする(3 = リーチ / 2 = t / 1 = o だけ)
		const unsigned long long occ = Me | You, e = ~occ;
		const unsigned long long hm = (t1 | rMe) & e, lm = ((o1 & ~t1) | rMe) & e, hy = (t2 | rYou) & e, ly = ((o2 & ~t2) | rYou) & e;

		// 3. ビット盤 4 枚を、棒ごとの 16 ビット(段ごとに 4 ビット)に並べ替える
		alignas(16) uint16_t w[NUM_STICK];
		{
			const __m128i p = _mm_unpacklo_epi8(_mm_cvtsi64_si128((long long)ly), _mm_cvtsi64_si128((long long)hy)), q = _mm_unpacklo_epi8(_mm_cvtsi64_si128((long long)lm), _mm_cvtsi64_si128((long long)hm));
			const __m128 t0 = _mm_castsi128_ps(_mm_unpacklo_epi16(p, q)), t3 = _mm_castsi128_ps(_mm_unpackhi_epi16(p, q));
			__m128i v0 = _mm_castps_si128(_mm_shuffle_ps(t0, t3, _MM_SHUFFLE(2, 0, 2, 0))), v1 = _mm_castps_si128(_mm_shuffle_ps(t0, t3, _MM_SHUFFLE(3, 1, 3, 1)));
			for (int k = 7; k >= 0; k--)
			{
				w[k] = (uint16_t)_mm_movemask_epi8(v0); w[8 + k] = (uint16_t)_mm_movemask_epi8(v1);
				v0 = _mm_add_epi8(v0, v0); v1 = _mm_add_epi8(v1, v1);
			}
		}

		// 4. 高さの分だけずらして、番号にする
		unsigned long long h[2] = {0, 0};
		for (int k = 0; k < 4; k++) { h[0] += SPREAD[occ >> (16 * k) & 255]; h[1] += SPREAD[occ >> (16 * k + 8) & 255]; }
		const __m256i ofs = _mm256_setr_epi32(CODE_OFS[0], CODE_OFS[1], CODE_OFS[2], CODE_OFS[3], CODE_OFS[4], 0, 0, 0);
		for (int k = 0; k < 2; k++)
		{
			const __m256i hh = _mm256_cvtepu8_epi32(_mm_cvtsi64_si128((long long)h[k]));
			const __m256i c = _mm256_srlv_epi32(_mm256_cvtepu16_epi32(_mm_load_si128((const __m128i*)(w + 8 * k))), _mm256_slli_epi32(hh, 2));
			_mm256_storeu_si256((__m256i*)(out + 8 * k), _mm256_add_epi32(_mm256_add_epi32(c, _mm256_permutevar8x32_epi32(ofs, hh)), _mm256_loadu_si256((const __m256i*)(KIND_OFS.data() + 8 * k))));
		}
	}
#else
	inline void indices(const unsigned long long Me, const unsigned long long You, unsigned long long, unsigned long long, uint32_t out[NUM_STICK]) { indices_naive(Me, You, out); }
#endif
}

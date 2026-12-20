#pragma once

#include "common.hpp"
#include <cstdint>

// 鉛直 10 面の「面パターン」特徴量。
//
// 探索側(code/evaluate_plane.hpp)・重みファイル(code/eval_weights_plane.hpp)・変換ツール
// (code/tools/plane_weights_tool.cpp)・今後の学習側が、すべてこのファイルの定義を使う。
// 面の番号・棒の向き・状態番号の付け方を 1 か所にして、学習と探索が食い違わないようにするため。
//
// ■ 面(10 枚)と棒の並び
//   面 0..3 : y = 0..3 の面。棒 i は x = i
//   面 4..7 : x = 0..3 の面。棒 i は y = i
//   面 8    : x = y の面。    棒 i は (x, y) = (i, i)
//   面 9    : x + y = 3 の面。棒 i は (x, y) = (i, 3 - i)
//
// 10 面すべてが同じ重み表を使う(外側・内側・斜めの区別はしない)。
//
// ■ 棒の符号(0..30)
//   code = (2^h - 1) + c      h = 高さ(0..4)、c = 下の段を下位ビットとして「自」の石を 1 とした h ビットの値
//   「自」= Me = 手番側の石(探索の board.b.Me と同じ向き。core_feature.hpp と同じ)
//
// ■ 面の添字 idx31(0..923520)
//   idx31 = code0 + 31*code1 + 31^2*code2 + 31^3*code3
//   マスごとの値を 空 = 0 / 敵 = 1 / 自 = 2 とすると、idx31 = Σ (31^棒 * 2^段 * 値) と書ける
//   (2^h - 1 = Σ_{段<h} 2^段 なので)。indices() はこの加法性を使って表引きだけで求める。
//
// ■ 状態番号 state(0..137506)
//   葉に現れうる状態(面内 10 本の筋に、完成した 4 連も「同色 3 つ + 今置ける空きマス」も無い)だけを残し、
//   左右反転(棒の並びの逆順)を同一視して、代表(idx31 の小さい方)の昇順に 0 から番号を振る。
//   葉に現れえない状態は state = -1。
//   個数は 有効 274,837 / 左右反転の同一視後 137,507(設計書 §2.3。init で照合する)。

namespace plane_feat
{
	inline constexpr int NUM_PLANE = 10;
	inline constexpr int NUM_IDX   = 31 * 31 * 31 * 31;   // 923,521
	inline constexpr int NUM_VALID = 274837;              // 葉に現れうる状態の数(左右反転を区別)
	inline constexpr int NUM_STATE = 137507;              // 同上(左右反転を同一視)= 重みの個数 / 手番

	inline constexpr int POW31[4] = {1, 31, 961, 29791};

	// 面 p の棒 i の (x, y)
	inline constexpr void column_xy(int p, int i, int& x, int& y)
	{
		if (p < 4)       { x = i;     y = p;     }
		else if (p < 8)  { x = p - 4; y = i;     }
		else if (p == 8) { x = i;     y = i;     }
		else             { x = i;     y = 3 - i; }
	}

	// ---- 添字の計算(探索用。表引き 16 回 + 加算)----
	// LAYER_TBL[k][b][p] = 段の 16 ビット(ビット位置 x + 4y)の k 番目のバイトが b のとき、
	//                      面 p の添字に入る Σ 31^棒(段の重み 2^z は呼び出し側でシフトして掛ける)。
	// 1 要素 64 バイト(面 10 個 + 詰め物 6 個)。全体で 32 KiB。
	struct LayerTbl
	{
		alignas(64) uint32_t v[2][256][16];
		constexpr LayerTbl() : v()
		{
			for (int k = 0; k < 2; k++) for (int b = 0; b < 256; b++) for (int bit = 0; bit < 8; bit++)
			{
				if (!(b >> bit & 1)) continue;
				const int pos = k * 8 + bit, x = pos % 4, y = pos / 4;
				v[k][b][y]     += POW31[x];                 // y = 一定の面
				v[k][b][4 + x] += POW31[y];                 // x = 一定の面
				if (x == y)     v[k][b][8] += POW31[x];     // x = y の面
				if (x + y == 3) v[k][b][9] += POW31[x];     // x + y = 3 の面
			}
		}
	};
	inline constexpr LayerTbl LAYER_TBL{};

	// 10 面の idx31 を out[0..9] に書く(out は 16 要素。10..15 は詰め物で値は不定)。
	inline void indices(const unsigned long long Me, const unsigned long long You, uint32_t out[16])
	{
		const unsigned long long occ = Me | You;
		for (int j = 0; j < 16; j++) out[j] = 0;
		for (int z = 0; z < SIZE; z++)
		{
			const unsigned o = (unsigned)(occ >> (16 * z)) & 0xffffu;
			const unsigned m = (unsigned)(Me  >> (16 * z)) & 0xffffu;
			const uint32_t* const a = LAYER_TBL.v[0][o & 255];
			const uint32_t* const b = LAYER_TBL.v[1][o >> 8];
			const uint32_t* const c = LAYER_TBL.v[0][m & 255];
			const uint32_t* const d = LAYER_TBL.v[1][m >> 8];
			for (int j = 0; j < 16; j++) out[j] += (a[j] + b[j] + c[j] + d[j]) << z;
		}
	}

	// 面の評価値 = 10 面の重みの和。t は「idx31 で引く int16 表」の先頭(PlaneWeights::table(side))。
	inline int term(const unsigned long long Me, const unsigned long long You, const int16_t* const t)
	{
		alignas(64) uint32_t idx[16];
		indices(Me, You, idx);
		int v = 0;
		for (int p = 0; p < NUM_PLANE; p++) v += t[idx[p]];
		return v;
	}

	// 定義どおりの素朴な計算(検証・ツール用)。面 p の idx31 を返す。
	inline int index_naive(const unsigned long long Me, const unsigned long long You, int p)
	{
		int idx = 0;
		for (int i = 0; i < 4; i++)
		{
			int x = 0, y = 0;
			column_xy(p, i, x, y);
			int h = 0, c = 0;
			for (int z = 0; z < SIZE; z++)
			{
				const unsigned long long bit = BIT(x, y, z);
				if (!((Me | You) & bit)) break;
				if (Me & bit) c |= 1 << z;
				h++;
			}
			idx += POW31[i] * ((1 << h) - 1 + c);
		}
		return idx;
	}

	// ---- 棒の符号と面の添字の分解 ----
	inline constexpr int code_height(int code) { int h = 0; while ((2 << h) - 1 <= code) h++; return h; }
	inline constexpr int code_color(int code)  { return code - ((1 << code_height(code)) - 1); }

	// idx31 → 16 マス。cell[棒][段] = 0 空 / 1 敵 / 2 自
	inline constexpr void decode(int idx, int cell[4][4])
	{
		for (int i = 0; i < 4; i++)
		{
			const int code = idx % 31; idx /= 31;
			const int h = code_height(code), c = code_color(code);
			for (int z = 0; z < 4; z++) cell[i][z] = z >= h ? 0 : (c >> z & 1) ? 2 : 1;
		}
	}

	// 左右反転(棒の並びを逆順にした idx31)
	inline constexpr int mirror(int idx)
	{
		const int c0 = idx % 31, c1 = idx / 31 % 31, c2 = idx / 961 % 31, c3 = idx / 29791;
		return c3 + 31 * c2 + 961 * c1 + 29791 * c0;
	}

	// 棒 4 本を人が読める文字列にする(下から順。M = 自 / Y = 敵 / - = 空。棒の区切りは '|')。例 "MY--|----|YYM-|M---"
	inline string to_string(int idx)
	{
		int cell[4][4] = {};
		decode(idx, cell);
		string s;
		for (int i = 0; i < 4; i++)
		{
			if (i) s += '|';
			for (int z = 0; z < 4; z++) s += "-YM"[cell[i][z]];
		}
		return s;
	}

	// 葉に現れうる状態か(面内 10 本の筋に、完成した 4 連も「同色 3 つ + 今置ける空きマス」も無い)
	inline bool is_leaf_state(int idx)
	{
		int cell[4][4] = {};
		decode(idx, cell);
		int height[4] = {};
		for (int i = 0; i < 4; i++) for (int z = 0; z < 4; z++) if (cell[i][z]) height[i] = z + 1;

		// 面内の筋 10 本: 縦 4 / 横 4 / 斜め 2。マスは (棒, 段)
		static const int LINE[10][4][2] = {
			{{0,0},{0,1},{0,2},{0,3}}, {{1,0},{1,1},{1,2},{1,3}}, {{2,0},{2,1},{2,2},{2,3}}, {{3,0},{3,1},{3,2},{3,3}},
			{{0,0},{1,0},{2,0},{3,0}}, {{0,1},{1,1},{2,1},{3,1}}, {{0,2},{1,2},{2,2},{3,2}}, {{0,3},{1,3},{2,3},{3,3}},
			{{0,0},{1,1},{2,2},{3,3}}, {{0,3},{1,2},{2,1},{3,0}},
		};
		for (const auto& ln : LINE)
		{
			int n[3] = {};
			int ei = -1, ez = -1;
			for (int k = 0; k < 4; k++)
			{
				const int v = cell[ln[k][0]][ln[k][1]];
				n[v]++;
				if (v == 0) ei = ln[k][0], ez = ln[k][1];
			}
			if (n[1] == 4 || n[2] == 4) return false;                             // 完成した 4 連
			if ((n[1] == 3 || n[2] == 3) && n[0] == 1 && height[ei] == ez) return false;   // 即勝ちマス
		}
		return true;
	}

	// ---- 状態番号の表 ----
	// STATE_OF_IDX[idx31] = state(0..NUM_STATE-1)。葉に現れえない状態は -1。
	// IDX_OF_STATE[state] = 代表の idx31(左右反転のうち小さい方)。
	inline vector<int32_t> STATE_OF_IDX;
	inline vector<int32_t> IDX_OF_STATE;

	// main() の先頭で一度呼ぶ(並列領域の外で)。2 回目以降は何もしない。
	// 個数が設計書の値と合わなければ false(定義が壊れている)。
	inline bool init()
	{
		if (!STATE_OF_IDX.empty()) return true;
		vector<int32_t> s(NUM_IDX, -1), rep;
		int valid = 0;
		for (int idx = 0; idx < NUM_IDX; idx++)
		{
			if (!is_leaf_state(idx)) continue;
			valid++;
			const int m = mirror(idx);
			if (m < idx) s[idx] = s[m];                        // 代表(小さい方)は先に番号が付いている
			else { s[idx] = (int32_t)rep.size(); rep.push_back(idx); }
		}
		if (valid != NUM_VALID || (int)rep.size() != NUM_STATE) return false;
		STATE_OF_IDX.swap(s);
		IDX_OF_STATE.swap(rep);
		return true;
	}
}

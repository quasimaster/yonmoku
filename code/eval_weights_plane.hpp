#pragma once

#include "plane_feature.hpp"
#include <cstdio>
#include <cstring>

// 面パターン表の重み(バイナリファイル)。
//
// AI が読むのはバイナリだけ。中身を確認したいときは code/tools/plane_weights_tool.cpp で CSV に変換する。
//
// ■ 重みの分け方
//   手番 2(0 = fir 先手用 = 黒番の局面 / 1 = sec 後手用 = 白番の局面)× 状態 137,507 = 275,014 個。
//   手数(turn)による区分は無い。面の種類(外側・内側・斜め)による区別も無く、10 面すべてが同じ表を使う。
//
// ■ ファイル形式(リトルエンディアン。全 64 + 2 * 275,014 = 550,092 バイト)
//   offset  size  内容
//        0     8  識別子 "YONPLANE"
//        8     4  uint32 形式の版 = 2(版 1 = 手番 2 × バケット 4 × 種類 3 の旧形式。読めない)
//       12     4  uint32 手番の数 = 2
//       16     4  uint32 状態数   = 137507(plane_feat::NUM_STATE)
//       20    12  予約(0)
//       32    32  モデル名(ASCII。余りは 0 埋め)
//       64     -  int16 の重み。並びは [手番][状態番号]
//
// 重みは「葉で次に打つ側(Me)から見た値」。状態番号の定義は plane_feature.hpp。
//
// ■ 読み込み後の持ち方
//   探索では状態番号への変換を省くため、31^4 の添字で直接引ける表に展開して持つ
//   (int16 * 2 * 923,521 = 約 3.5 MiB。葉に現れえない状態の要素は 0)。
//
// 入出力は cstdio で書く(MinGW ではヘッダの inline 関数内の ifstream が -O1 以上で落ちるため)。

struct PlaneWeights
{
	static constexpr int NUM_SIDE = 2;
	static constexpr uint32_t FORMAT_VERSION = 2;
	static constexpr int HEADER_SIZE = 64;
	static constexpr size_t DENSE_SIZE = (size_t)NUM_SIDE * plane_feat::NUM_STATE;
	static constexpr size_t TABLE_SIZE = (size_t)NUM_SIDE * plane_feat::NUM_IDX;

	string name;
	vector<int16_t> dense;   // [手番][状態番号](ファイルの中身そのまま)
	vector<int16_t> tbl;     // [手番][idx31](探索用に展開したもの)

	static size_t dense_at(int side, int state) { return (size_t)side * plane_feat::NUM_STATE + state; }

	// 探索用: 手番 side の表の先頭。面の重みは table(side)[idx31]
	const int16_t* table(int side) const { return tbl.data() + (size_t)side * plane_feat::NUM_IDX; }

	bool all_zero() const
	{
		for (const int16_t v : dense) if (v) return false;
		return true;
	}

	void set_zero(const string& model_name)
	{
		name = model_name;
		dense.assign(DENSE_SIZE, 0);
		tbl.clear();
	}

	// dense → tbl。plane_feat::init() 済みであること。
	void expand()
	{
		tbl.assign(TABLE_SIZE, 0);
		for (int side = 0; side < NUM_SIDE; side++)
		{
			const int16_t* const src = dense.data() + (size_t)side * plane_feat::NUM_STATE;
			int16_t* const dst = tbl.data() + (size_t)side * plane_feat::NUM_IDX;
			for (int idx = 0; idx < plane_feat::NUM_IDX; idx++)
			{
				const int32_t s = plane_feat::STATE_OF_IDX[idx];
				if (s >= 0) dst[idx] = src[s];
			}
		}
	}

	static bool host_is_little_endian()
	{
		const uint16_t one = 1;
		unsigned char c;
		memcpy(&c, &one, 1);
		return c == 1;
	}
	static uint32_t get_u32(const unsigned char* p) { return (uint32_t)p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24; }
	static void put_u32(unsigned char* p, uint32_t v) { p[0] = v & 255; p[1] = v >> 8 & 255; p[2] = v >> 16 & 255; p[3] = v >> 24 & 255; }

	// 読み込み。失敗したら false を返し、*err に理由を入れる(このオブジェクトの中身は変えない)。
	// do_expand = false なら探索用の表を作らない(変換ツール用)。
	bool load(const string& path, string* err, bool do_expand = true)
	{
		auto fail = [&](const string& msg) { if (err) *err = path + ": " + msg; return false; };
		if (!host_is_little_endian()) return fail("big-endian host is not supported");
		if (!plane_feat::init()) return fail("plane_feat::init failed (state count mismatch)");

		FILE* fp = fopen(path.c_str(), "rb");
		if (!fp) return fail("cannot open");
		unsigned char h[HEADER_SIZE];
		if (fread(h, 1, HEADER_SIZE, fp) != (size_t)HEADER_SIZE) { fclose(fp); return fail("too short (header)"); }
		if (memcmp(h, "YONPLANE", 8) != 0) { fclose(fp); return fail("bad magic (not a plane weights file)"); }
		const uint32_t ver = get_u32(h + 8), ns = get_u32(h + 12), nst = get_u32(h + 16);
		if (ver != FORMAT_VERSION) { fclose(fp); return fail("unsupported format version " + std::to_string(ver) + " (expected 2)"); }
		if (ns != (uint32_t)NUM_SIDE || nst != (uint32_t)plane_feat::NUM_STATE)
		{
			fclose(fp);
			return fail("shape mismatch (side/state = " + std::to_string(ns) + "/" + std::to_string(nst) + ")");
		}
		vector<int16_t> d(DENSE_SIZE);
		const size_t got = fread(d.data(), sizeof(int16_t), DENSE_SIZE, fp);
		const bool extra = got == DENSE_SIZE && fgetc(fp) != EOF;   // 余分なデータがあれば壊れたファイルとみなす
		fclose(fp);
		if (got != DENSE_SIZE) return fail("too short (weights)");
		if (extra) return fail("too long (trailing data)");

		char nm[33];
		memcpy(nm, h + 32, 32);
		nm[32] = '\0';
		name = nm;
		dense.swap(d);
		if (do_expand) expand(); else tbl.clear();
		return true;
	}

	// 書き出し。既存ファイルがあっても上書きする(上書きの可否は呼び出し側で判断すること)。
	bool save(const string& path, string* err) const
	{
		auto fail = [&](const string& msg) { if (err) *err = path + ": " + msg; return false; };
		if (!host_is_little_endian()) return fail("big-endian host is not supported");
		if (dense.size() != DENSE_SIZE) return fail("weights are not set");

		unsigned char h[HEADER_SIZE] = {};
		memcpy(h, "YONPLANE", 8);
		put_u32(h + 8, FORMAT_VERSION);
		put_u32(h + 12, NUM_SIDE);
		put_u32(h + 16, plane_feat::NUM_STATE);
		memcpy(h + 32, name.c_str(), min<size_t>(name.size(), 31));   // 31 文字まで(終端の 0 を必ず残す)

		FILE* fp = fopen(path.c_str(), "wb");
		if (!fp) return fail("cannot open for writing");
		bool ok = fwrite(h, 1, HEADER_SIZE, fp) == (size_t)HEADER_SIZE;
		ok = ok && fwrite(dense.data(), sizeof(int16_t), DENSE_SIZE, fp) == DENSE_SIZE;
		ok = (fclose(fp) == 0) && ok;
		return ok ? true : fail("write failed");
	}
};

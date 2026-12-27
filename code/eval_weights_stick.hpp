#pragma once
// =============================================================================
//  eval_weights_stick.hpp : plane_US_stick / plane_US_stick_NN の重み(バイナリファイル、拡張子 .stick)
//
// ■ 評価値(次に打つ側から見た値)
//     面の点数の和(10 枚。plane と同じ)
//   + 棒の点数の和(16 本)+ リーチの点数の和(16 本。手数の区分ごと)          … plane_US_stick はここまで
//   + 小さな NN(16 本の棒の「数 16 個の組」を足し、中間 24 個を通して 1 つの点数にする)  … plane_US_stick_NN だけ
//   番号の定義は plane_feature.hpp(面)と stick_feature.hpp(棒)。
//
// ■ ファイル形式(リトルエンディアン。手番 = 0 fir 先手用 / 1 sec 後手用)
//   offset  size  内容
//        0     8  識別子 "YONSTICK"
//        8     4  uint32 形式の版 = 1
//       12     4  uint32 NN の有無(0 / 1)
//       16     4  uint32 面の状態数 = 137507
//       20     4  uint32 棒の番号の数 = 209715
//       24     4  uint32 リーチの番号の数 = 1023
//       28     4  uint32 手数の区分の数 = 12
//       32    32  モデル名(ASCII。31 文字まで、余りは 0 埋め)
//       64     -  int16 面  [手番][状態番号]
//        -     -  int16 棒  [手番][棒の番号]
//        -     -  int16 リーチ [手番][手数の区分][リーチの番号]
//   NN があるときだけ、続けて
//        -     -  int16 棒の数の組 [手番][棒の番号][16]
//        -     -  手番ごとに int32 のずらす量 2 つ(shift_h, shift_o)、int32 bias[24]、int32 bias_turn[24]、int16 a[24][16]、int16 b[24]
//
// ■ NN の計算(全部整数。どの CPU でも同じ値になる)
//     v[k]  = Σ(棒 16 本) 数の組[番号][k]                          … int16 に収まるように学習側が縮めてある
//     y[h]  = min(max(Σ_k a[h][k] v[k] + bias[h] + bias_turn[h] × (turn - 32), 0) >> shift_h, 32767)
//     点数  = (Σ_h b[h] y[h] + 2^(shift_o - 1)) >> shift_o          … 途中の和が int32 に収まるように学習側が縮めてある
// =============================================================================
#include "eval_weights_plane.hpp"
#include "stick_feature.hpp"

struct StickWeights
{
	static constexpr int VEC = 16, HID = 24, TURN0 = 32;
	static constexpr uint32_t FORMAT_VERSION = 1;
	static constexpr int HEADER_SIZE = 64;
	static constexpr size_t NI = stick_feat::NUM_IDX, NR = stick_feat::NUM_REACH_IDX, NB = stick_feat::NUM_BAND;

	struct Net
	{
		int32_t shift_h = 0, shift_o = 1, bias[HID] = {}, bias_turn[HID] = {};
		int16_t a[HID][VEC] = {}, b[HID] = {};
	};

	string name;
	bool nn = false;
	PlaneWeights plane;        // 面の表
	vector<int16_t> stick;     // [手番][棒の番号]
	vector<int16_t> reach;     // [手番][手数の区分][リーチの番号]
	vector<int16_t> vec;       // [手番][棒の番号][VEC](NN のときだけ)
	Net net[2];

	// ---- 探索用に作り直した形 ----
	vector<int16_t> tbl;       // [手番][手数の区分][棒の番号] = 棒の点数 + リーチの点数(引く回数を 16 回に減らす)
	struct FastNet
	{
		int16_t a[VEC / 2][HID / 8][16];   // [入力 2 つの組][中間 8 個ずつ][中間ごとに (a[h][2p], a[h][2p + 1])]
		int32_t b[HID];
		int32_t bias[65][HID];             // [turn]
		int32_t shift_h, shift_o;
	};
	FastNet fnet[2];

	void set_zero(const string& model_name, const bool with_nn)
	{
		name = model_name;
		nn = with_nn;
		plane.set_zero(model_name);
		stick.assign(2 * NI, 0);
		reach.assign(2 * NB * NR, 0);
		vec.assign(nn ? 2 * NI * VEC : 0, 0);
		net[0] = net[1] = Net{};
		tbl.clear();
	}

	// ファイルの中身 → 探索用の形
	void expand()
	{
		plane.expand();
		tbl.resize(2 * NB * NI);
		vector<int32_t> r(NI);
		for (size_t i = 0; i < NI; i++) r[i] = stick_feat::reach_index((int)i);
		for (size_t s = 0; s < 2; s++) for (size_t b = 0; b < NB; b++) for (size_t i = 0; i < NI; i++)
			tbl[(s * NB + b) * NI + i] = (int16_t)max(-32768, min(32767, stick[s * NI + i] + reach[(s * NB + b) * NR + r[i]]));
		for (int s = 0; s < 2; s++)
		{
			const Net& n = net[s];
			FastNet& f = fnet[s];
			for (int p = 0; p < VEC / 2; p++) for (int h = 0; h < HID; h++)
				f.a[p][h / 8][h % 8 * 2] = n.a[h][2 * p], f.a[p][h / 8][h % 8 * 2 + 1] = n.a[h][2 * p + 1];
			for (int h = 0; h < HID; h++) f.b[h] = n.b[h];
			for (int t = 0; t <= 64; t++) for (int h = 0; h < HID; h++) f.bias[t][h] = n.bias[h] + n.bias_turn[h] * (t - TURN0);
			f.shift_h = n.shift_h;
			f.shift_o = n.shift_o;
		}
	}

	// NN の点数。idx = 棒の番号 16 個
	int nn_term(const int side, const int turn, const uint32_t idx[stick_feat::NUM_STICK]) const
	{
		const int16_t* const v = vec.data() + (size_t)side * NI * VEC;
		const FastNet& f = fnet[side];
#if defined(__AVX2__)
		static_assert(VEC == 16 && HID == 24, "layout");
		__m256i x = _mm256_setzero_si256();
		for (int s = 0; s < stick_feat::NUM_STICK; s++) x = _mm256_add_epi16(x, _mm256_loadu_si256((const __m256i*)(v + (size_t)idx[s] * VEC)));
		int32_t pr[VEC / 2];   // 入力 2 つ(int16)ずつの組
		_mm256_storeu_si256((__m256i*)pr, x);
		__m256i y[3];
		for (int g = 0; g < 3; g++) y[g] = _mm256_loadu_si256((const __m256i*)(f.bias[turn] + 8 * g));
		for (int p = 0; p < VEC / 2; p++)
		{
			const __m256i q = _mm256_set1_epi32(pr[p]);
			for (int g = 0; g < 3; g++) y[g] = _mm256_add_epi32(y[g], _mm256_madd_epi16(q, _mm256_loadu_si256((const __m256i*)f.a[p][g])));
		}
		const __m128i sh = _mm_cvtsi32_si128(f.shift_h);
		const __m256i top = _mm256_set1_epi32(32767), z = _mm256_setzero_si256();
		__m256i o = z;
		for (int g = 0; g < 3; g++)
			o = _mm256_add_epi32(o, _mm256_mullo_epi32(_mm256_min_epi32(_mm256_sra_epi32(_mm256_max_epi32(y[g], z), sh), top), _mm256_loadu_si256((const __m256i*)(f.b + 8 * g))));
		__m128i r = _mm_add_epi32(_mm256_castsi256_si128(o), _mm256_extracti128_si256(o, 1));
		r = _mm_add_epi32(r, _mm_unpackhi_epi64(r, r));
		r = _mm_add_epi32(r, _mm_shuffle_epi32(r, 1));
		return (_mm_cvtsi128_si32(r) + (1 << (f.shift_o - 1))) >> f.shift_o;
#else
		int16_t x[VEC] = {};
		for (int s = 0; s < stick_feat::NUM_STICK; s++) for (int k = 0; k < VEC; k++) x[k] = (int16_t)(x[k] + v[(size_t)idx[s] * VEC + k]);
		int32_t o = 0;
		for (int h = 0; h < HID; h++)
		{
			int32_t y = f.bias[turn][h];
			for (int p = 0; p < VEC / 2; p++) y += f.a[p][h / 8][h % 8 * 2] * x[2 * p] + f.a[p][h / 8][h % 8 * 2 + 1] * x[2 * p + 1];
			o += min(max(y, 0) >> f.shift_h, 32767) * f.b[h];
		}
		return (o + (1 << (f.shift_o - 1))) >> f.shift_o;
#endif
	}

	// 面の点数に足す値(棒 + リーチ + NN)。side = 次に打つ側(0 = 先手 / 1 = 後手)、rMe / rYou = Board::reach
	int term(const int side, const int turn, const Board& b, const unsigned long long rMe, const unsigned long long rYou) const
	{
		uint32_t idx[stick_feat::NUM_STICK];
		stick_feat::indices(b.Me, b.You, rMe, rYou, idx);
		const int16_t* const t = tbl.data() + ((size_t)side * NB + stick_feat::band(turn)) * NI;
		int v = 0;
		for (int s = 0; s < stick_feat::NUM_STICK; s++) v += t[idx[s]];
		return nn ? v + nn_term(side, turn, idx) : v;
	}

	// ファイルの先頭が "YONSTICK" か
	static bool is_file(const string& path)
	{
		FILE* fp = fopen(path.c_str(), "rb");
		if (!fp) return false;
		char m[8];
		const bool r = fread(m, 1, 8, fp) == 8 && memcmp(m, "YONSTICK", 8) == 0;
		fclose(fp);
		return r;
	}

	// 読み込み。失敗したら false を返し、*err に理由を入れる
	bool load(const string& path, string* err)
	{
		const auto fail = [&](const string& msg) { if (err) *err = path + ": " + msg; return false; };
		if (!PlaneWeights::host_is_little_endian()) return fail("big-endian host is not supported");
		if (!plane_feat::init()) return fail("plane_feat::init failed (state count mismatch)");
		FILE* fp = fopen(path.c_str(), "rb");
		if (!fp) return fail("cannot open");
		unsigned char h[HEADER_SIZE];
		const auto close_fail = [&](const string& msg) { fclose(fp); return fail(msg); };
		if (fread(h, 1, HEADER_SIZE, fp) != (size_t)HEADER_SIZE) return close_fail("too short (header)");
		if (memcmp(h, "YONSTICK", 8) != 0) return close_fail("bad magic (not a stick weights file)");
		const auto u = [&](int at) { return PlaneWeights::get_u32(h + at); };
		if (u(8) != FORMAT_VERSION) return close_fail("unsupported format version " + std::to_string(u(8)) + " (expected 1)");
		if (u(12) > 1 || u(16) != (uint32_t)plane_feat::NUM_STATE || u(20) != (uint32_t)NI || u(24) != (uint32_t)NR || u(28) != (uint32_t)NB) return close_fail("shape mismatch");
		char nm[33];
		memcpy(nm, h + 32, 32);
		nm[32] = '\0';
		set_zero(nm, u(12) == 1);
		bool ok = true;
		transfer([&](void* p, size_t size, size_t n) { ok = ok && fread(p, size, n, fp) == n; });
		const bool extra = ok && fgetc(fp) != EOF;
		fclose(fp);
		if (!ok) return fail("too short (weights)");
		if (extra) return fail("too long (trailing data)");
		if (nn) for (const Net& n : net) if (n.shift_h < 0 || n.shift_h > 30 || n.shift_o < 1 || n.shift_o > 30) return fail("bad shift");
		expand();
		return true;
	}

	// 書き出し。既存ファイルがあっても上書きする
	bool save(const string& path, string* err)
	{
		const auto fail = [&](const string& msg) { if (err) *err = path + ": " + msg; return false; };
		if (!PlaneWeights::host_is_little_endian()) return fail("big-endian host is not supported");
		if (plane.dense.size() != PlaneWeights::DENSE_SIZE || stick.size() != 2 * NI) return fail("weights are not set");
		unsigned char h[HEADER_SIZE] = {};
		memcpy(h, "YONSTICK", 8);
		const uint32_t v[6] = {FORMAT_VERSION, nn, (uint32_t)plane_feat::NUM_STATE, (uint32_t)NI, (uint32_t)NR, (uint32_t)NB};
		for (int i = 0; i < 6; i++) PlaneWeights::put_u32(h + 8 + 4 * i, v[i]);
		memcpy(h + 32, name.c_str(), min<size_t>(name.size(), 31));
		FILE* fp = fopen(path.c_str(), "wb");
		if (!fp) return fail("cannot open for writing");
		bool ok = fwrite(h, 1, HEADER_SIZE, fp) == (size_t)HEADER_SIZE;
		transfer([&](void* p, size_t size, size_t n) { ok = ok && fwrite(p, size, n, fp) == n; });
		ok = (fclose(fp) == 0) && ok;
		return ok ? true : fail("write failed");
	}

private:
	// 見出しの後の中身を、ファイルの順に io(先頭, 1 個の大きさ, 個数) へ渡す(読み書きで共通)
	template<class IO> void transfer(IO io)
	{
		io(plane.dense.data(), 2, plane.dense.size());
		io(stick.data(), 2, stick.size());
		io(reach.data(), 2, reach.size());
		if (!nn) return;
		io(vec.data(), 2, vec.size());
		for (Net& n : net)
		{
			io(&n.shift_h, 4, 1);
			io(&n.shift_o, 4, 1);
			io(n.bias, 4, HID);
			io(n.bias_turn, 4, HID);
			io(n.a, 2, HID * VEC);
			io(n.b, 2, HID);
		}
	}
};

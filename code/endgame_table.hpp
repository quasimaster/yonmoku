#pragma once
// =============================================================================
//  endgame_table.hpp : 最終盤の判定表(turn 57 以上 = 残り 8 マス以下)を読み込んで引く
//
//  表の値の正しさは Lean で検証済み。このヘッダと探索への組み込みは Lean の対象外。
//  表は turn 57 用(eval8)と turn 58〜65 用(eval7)の 2 つ。ファイルの用意は weights/endgame/README.md。
//
//  使える局面(呼ぶ側が必ず守る。破ると、エラーにならずに間違った値が返ることがある):
//    1. turn >= 57 で turn = 石の数 + 1。石が重ならず、重力に従う。 2. まだ四目が無い。
//    3. すぐ置けるマスに、どちらの色のリーチも無い(制約(C))。
//  戻り値は手番側から見た +1 / 0 / -1。勝つまでの手数は分からない。
//  load() は起動時に 1 回だけ呼ぶ。eval() は読むだけなので、複数のスレッドから同時に呼べる。
// =============================================================================
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <stdexcept>
#include <string>
#include <vector>

namespace egtable {
typedef unsigned long long u64;

// ---- SHA-256(FIPS 180-4)。読み込んだファイルが Lean で検査したものと同じかを確かめる ----
inline std::string sha256_hex(const std::vector<unsigned char>& m)
{
	static const uint32_t K[64] = {
		0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
		0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
		0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
		0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2 };
	uint32_t h[8] = {0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19};
	auto rot = [](uint32_t x, int n) { return (x >> n) | (x << (32 - n)); };
	auto block = [&](const unsigned char* p) {
		uint32_t w[64];
		for (int i = 0; i < 16; i++) w[i] = uint32_t(p[4*i]) << 24 | uint32_t(p[4*i+1]) << 16 | uint32_t(p[4*i+2]) << 8 | p[4*i+3];
		for (int i = 16; i < 64; i++)
			w[i] = w[i-16] + (rot(w[i-15],7) ^ rot(w[i-15],18) ^ (w[i-15] >> 3)) + w[i-7] + (rot(w[i-2],17) ^ rot(w[i-2],19) ^ (w[i-2] >> 10));
		uint32_t a=h[0],b=h[1],c=h[2],d=h[3],e=h[4],f=h[5],g=h[6],t=h[7];
		for (int i = 0; i < 64; i++)
		{
			const uint32_t t1 = t + (rot(e,6)^rot(e,11)^rot(e,25)) + ((e&f)^(~e&g)) + K[i] + w[i];
			const uint32_t t2 = (rot(a,2)^rot(a,13)^rot(a,22)) + ((a&b)^(a&c)^(b&c));
			t=g; g=f; f=e; e=d+t1; d=c; c=b; b=a; a=t1+t2;
		}
		h[0]+=a; h[1]+=b; h[2]+=c; h[3]+=d; h[4]+=e; h[5]+=f; h[6]+=g; h[7]+=t;
	};
	const size_t n = m.size(), full = n / 64;
	for (size_t i = 0; i < full; i++) block(m.data() + 64 * i);
	unsigned char tail[128] = {};
	const size_t r = n - 64 * full, tl = r < 56 ? 64 : 128;
	if (r) std::memcpy(tail, m.data() + 64 * full, r);
	tail[r] = 0x80;
	for (int i = 0; i < 8; i++) tail[tl - 1 - i] = (unsigned char)(uint64_t(n) * 8 >> (8 * i));
	block(tail); if (tl == 128) block(tail + 64);
	char out[65];
	for (int i = 0; i < 8; i++) std::snprintf(out + 8 * i, 9, "%08x", h[i]);
	return out;
}

struct Node { uint32_t f, lo, hi; };
struct Geo7 { u64 empty; uint32_t root; uint8_t residual[76]; };
struct Geo8 { u64 empty, packed; uint32_t root; };

class Table
{
	// turn 58〜65
	u64 lines7[76]; std::vector<Node> nodes7; std::vector<Geo7> geo7;
	// turn 57
	uint32_t e8 = 0; std::array<u64, 76> lines8; std::vector<Node> nodes8; std::vector<Geo8> geo8;
	std::array<uint8_t, 4096> pair_line;
	std::array<std::array<uint8_t, 8>, 64> incident{};
	std::array<uint8_t, 64> incident_count{};
	bool ready = false;

	static bool read_file(const std::string& path, const char* sha, std::vector<unsigned char>& b, std::string* err)
	{
		FILE* fp = std::fopen(path.c_str(), "rb");
		if (!fp) { *err = "判定表のファイルを開けません: " + path; return false; }
		std::fseek(fp, 0, SEEK_END); const long n = std::ftell(fp); std::fseek(fp, 0, SEEK_SET);
		b.resize(n > 0 ? size_t(n) : 0);
		const bool ok = n > 0 && std::fread(b.data(), 1, b.size(), fp) == b.size();
		std::fclose(fp);
		if (!ok) { *err = "判定表のファイルを読めません: " + path; return false; }
		if (sha256_hex(b) != sha) { *err = "判定表のファイルの sha256 が、検証済みのものと違います: " + path; return false; }
		return true;
	}
	struct Reader
	{
		const std::vector<unsigned char>& b; size_t p = 0;
		void get(void* d, size_t n) { if (n > b.size() - p) throw std::runtime_error("判定表のファイルが途中で終わっています"); std::memcpy(d, b.data() + p, n); p += n; }
	};

	// turn 58〜65
	int eval7(u64 me, u64 you) const
	{
		const u64 empty = ~(me | you);
		const auto it = std::lower_bound(geo7.begin(), geo7.end(), empty, [](const Geo7& g, u64 e) { return g.empty < e; });
		if (it == geo7.end() || it->empty != empty) throw std::out_of_range("判定表に無い形状です(turn 58〜)");
		uint32_t id = it->root;
		if (id < 3) return int(id) - 1;
		std::array<uint8_t, 512> features{};
		for (int i = 0; i < 76; ++i)
		{
			const unsigned s = it->residual[i];
			if (!(lines7[i] & you)) features[s] = 1;
			if (!(lines7[i] & me)) features[256 + s] = 1;
		}
		while (id >= 3) { const Node& n = nodes7[id]; id = features[n.f] ? n.hi : n.lo; }
		return int(id) - 1;
	}
	// turn 57
	int eval8(u64 me, u64 you) const
	{
		const u64 empty = ~(me | you);
		const auto it = std::lower_bound(geo8.begin(), geo8.end(), empty, [](const Geo8& g, u64 v) { return g.empty < v; });
		if (it == geo8.end() || it->empty != empty) throw std::out_of_range("判定表に無い形状です(turn 57)");
		uint32_t id = it->root;
		while (id >= 3)
		{
			const Node n = nodes8[id]; unsigned s = n.f % 1024; const bool other = n.f >= 1024; bool yes = false;
			const int first = __builtin_ctz(s), cell = int(it->packed >> (6 * first) & 63); s &= s - 1;
			if (s)
			{
				const int second = int(it->packed >> (6 * __builtin_ctz(s)) & 63); const auto line = pair_line[cell * 64 + second];
				if (line == 255) throw std::runtime_error("判定表の中身が不正です");
				yes = !(lines8[line] & (other ? me : you));
			}
			else
			{
				const u64 own = other ? you : me, bit = 1ULL << cell;
				for (int j = 0; j < incident_count[cell]; ++j) if ((lines8[incident[cell][j]] & ~own) == bit) { yes = true; break; }
			}
			id = yes ? n.hi : n.lo;
		}
		return int(id) - 1;
	}

public:
	// dir の 2 つのファイルを読む。無い・sha256 が違う・中身が不正なら false と理由
	bool load(const std::string& dir, std::string* err)
	{
		ready = false;
		try
		{
			std::vector<unsigned char> b;
			if (!read_file(dir + "/atlas_e7.bin", "9d80596fa16650dffa53768166fe9bfcf46aa31c7a06229bb78d748092111786", b, err)) return false;
			{
				Reader r{b}; char magic[4]; uint32_t h[3];
				r.get(magic, 4); r.get(h, 12); r.get(lines7, 608);          // 最大の空きマス数、節点の数、形状の数
				if (std::memcmp(magic, "QBDD", 4) || h[0] != 7) throw std::runtime_error("判定表(58 手目〜)の形式が違います");
				nodes7.resize(h[1]); r.get(nodes7.data(), size_t(h[1]) * 12);
				geo7.resize(h[2]);
				for (auto& g : geo7) { r.get(&g.empty, 8); r.get(&g.root, 4); r.get(g.residual, 76); }
				if (r.p != b.size()) throw std::runtime_error("判定表(58 手目〜)に余分なデータがあります");
			}
			if (!read_file(dir + "/atlas_canonical_compact_e8.bin", "29078062f258e9b550b21675eff539061d8d4c5a7c22b165cf14a8c24a379fbd", b, err)) return false;
			{
				Reader r{b}; uint32_t h[4];
				r.get(h, 16); r.get(lines8.data(), 608);
				if (h[0] != 0x32434451 || h[1] != 8) throw std::runtime_error("判定表(57 手目)の形式が違います");
				e8 = h[1]; nodes8.resize(h[2]); r.get(nodes8.data(), size_t(h[2]) * 12);
				geo8.resize(h[3]);
				for (auto& g : geo8) { r.get(&g.empty, 8); r.get(&g.packed, 8); r.get(&g.root, 4); }
				if (r.p != b.size()) throw std::runtime_error("判定表(57 手目)に余分なデータがあります");
			}
			pair_line.fill(255); incident_count.fill(0);
			for (unsigned j = 0; j < 76; ++j) for (int a = 0; a < 64; ++a) if (lines8[j] >> a & 1)
			{
				if (incident_count[a] >= 8) throw std::runtime_error("判定表の筋が不正です");
				incident[a][incident_count[a]++] = uint8_t(j);
				for (int c = 0; c < 64; ++c) if (a != c && (lines8[j] >> c & 1)) pair_line[a * 64 + c] = uint8_t(j);
			}
		}
		catch (const std::exception& e) { *err = e.what(); return false; }
		return ready = true;
	}
	bool loaded() const { return ready; }
	inline int eval(u64 me, u64 you, int turn) const { return turn == 57 ? eval8(me, you) : eval7(me, you); }
};
} // namespace egtable
inline egtable::Table g_endgame_table;

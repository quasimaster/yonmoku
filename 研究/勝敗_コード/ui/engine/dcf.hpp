// dcf.hpp : 黒側の双対証明書 D(F)(C(F) の色と偶奇を入れ替えたもの)。IDX = x + 4y + 16z。
// 前提: cf3.hppの筋表・ユーティリティを使う。
//
// 定義:局面 P(手番はどちらでもよい)。F = 高さが偶数(0 か 2)の柱の部分集合。
//   F の空きのうち 段1・段3(z 偶数)= FWc(白の確定分。白が先に置く)、段2・段4(z 奇数)= FBc(黒が追従で取る)。R = それ以外の空き(柱単位)。
//   黒の戦略: 白が F の柱に打てば真上(追従)、R に打てば R ゲームの応手。黒は F には自分から打たない。
//   R ゲーム(手番は P の手番から): R の空きだけで交互に打つ。
//     黒の勝ち: 実際の黒石(B ∪ R ゲームの黒石)が筋を含む。FBc は数えない。
//     白の勝ち(=証明失敗): 筋 L が B・FBc を含まず、L ⊂ W ∪ (R ゲームの白石) ∪ FWc。FWc は先に白に数える(悲観)。
//     黒番で R に打てる手が無い: 失敗(黒は F を自分から開けることになる)。
//   MODE 0 (BW): R ゲームで黒が勝てば成立 → P は黒勝ち。
//   MODE 1 (NL): さらに「どの筋も実際の黒石(B ∪ R ゲームの黒石)を含む」状態に達しても成立 → P で白は勝てない。
#pragma once
#include "cf3.hpp"
namespace DC {
typedef unsigned long long u64;
using CF::LN; using CF::NL; using CF::CLc; using CF::NCLc; using CF::colm; using CF::mvs; using CF::hgt; using CF::EVENZ; using CF::ODDZ;
// ---- 置換表(局面間共有。キー = 黒石・白石・F・MODE。値はこの 4 つだけで決まる)----
struct TE { u64 b, w; uint32_t k; int32_t v; };
static TE* tt = nullptr; static u64 ttmask = 0;
static void ttInit(int bits){ free(tt); tt = (TE*)calloc(1ull << bits, sizeof(TE)); ttmask = (1ull << bits) - 1; }
static inline u64 hh(u64 b, u64 w, uint32_t k){ u64 x = b * 0x9E3779B97F4A7C15ull ^ (w + 0x632BE59BD9B4E019ull) * 0xC2B2AE3D27D4EB4Full ^ (u64)(k + 7) * 0xD6E8FEB86659FD93ull; x ^= x >> 31; x *= 0x94D049BB133111EBull; x ^= x >> 29; return x; }
static inline int ttget(u64 b, u64 w, uint32_t k){ TE& e = tt[hh(b, w, k) & ttmask]; return (e.v && e.b == b && e.w == w && e.k == k) ? (e.v & 1) : -1; }
static inline void ttput(u64 b, u64 w, uint32_t k, int v){ TE& e = tt[hh(b, w, k) & ttmask]; e.b = b; e.w = w; e.k = k; e.v = 2 | v; }

static int MODE = 0, IRR = 1, LVL = 2;
static u64 RM, FBc, FWc; static uint32_t KEY;
static int nb, nw, np; static u64 bl[76], wl[76], wlN[76], pl[76]; // 黒の生きた筋 / 白の生きた筋とその R 部分 / 黒石を含まない筋(NL 用)
static long long nodes, lim, totalNodes = 0; static bool ab;
static inline int blackInfo(u64 B, u64 W, u64& thr, u64& rel){
	int alive = 0; thr = 0; rel = 0;
	for (int i = 0; i < nb; i++){ if (bl[i] & W) continue; u64 need = bl[i] & ~B; alive++; rel |= need; if (!(need & (need - 1))) thr |= need; }
	return alive;
}
static inline int whiteInfo(u64 B, u64 W, u64& thr, u64& rel){
	int alive = 0; thr = 0; rel = 0;
	for (int i = 0; i < nw; i++){ if (wl[i] & B) continue; u64 need = wlN[i] & ~W; alive++; rel |= need; if (!(need & (need - 1))) thr |= need; }
	return alive;
}
static inline bool whiteDead(u64 B){ for (int i = 0; i < np; i++) if (!(pl[i] & B)) return false; return true; }
// NL 用: 黒石を含まない筋の空きマス(無関係な柱の判定に加える)
static inline u64 plRel(u64 B, u64 W){ u64 r = 0; if (MODE != 1) return 0; for (int i = 0; i < np; i++) if (!(pl[i] & B)) r |= pl[i] & ~W; return r; }
static inline u64 reduceIrr(u64 cand, u64 empR, u64 rel){
	bool kept = false; u64 out = cand;
	for (u64 t = cand; t; ){ int c = __builtin_ctzll(t); u64 cm = colm(c & 15); t &= ~cm;
		if ((cm & empR) & rel) continue;
		if (!kept) kept = true; else out &= ~cm; }
	return out;
}
// 手の順序(cf と同じ型): me に生きた筋 4^(me の石数) + 相手に生きた筋 4^(相手の石数)-1。me/op には確定分を含めて渡す
static inline int order(u64 cand, u64 me, u64 op, int* ord){
	int sc[16], n = 0;
	for (u64 t = cand; t; t &= t - 1){ int c = __builtin_ctzll(t); int s = 0;
		for (int i = 0; i < NCLc[c]; i++){ u64 L = CLc[c][i];
			if (!(L & op)) s += 1 << (2 * __builtin_popcountll(L & me));
			if (!(L & me)) s += (1 << (2 * __builtin_popcountll(L & op))) - 1; }
		int j = n++; while (j && sc[j - 1] < s){ sc[j] = sc[j - 1]; ord[j] = ord[j - 1]; j--; } sc[j] = s; ord[j] = c; }
	return n;
}
static bool dW(u64 B, u64 W);
static bool dB(u64 B, u64 W){ // 黒番。true = 成立(黒が勝つ / NL では白死も)
	if (ab) return false;
	u64 occ = B | W, mv = mvs(occ) & RM;
	u64 bthr, brel; int balive = blackInfo(B, W, bthr, brel);
	if (bthr & mv) return true;
	if (MODE == 1 && whiteDead(B)) return true;
	if (!mv) return false;                 // 黒が R で打てない → 失敗
	if (MODE == 0 && !balive) return false;
	u64 wthr, wrel; whiteInfo(B, W, wthr, wrel);
	u64 wp = wthr & mv, cand;
	if (wp){ if (wp & (wp - 1)) return false; cand = wp; }
	else { cand = mv & ~(wthr >> 16); if (!cand) return false; if (IRR) cand = reduceIrr(cand, RM & ~occ, brel | wrel | plRel(B, W)); }
	int v = ttget(B, W, KEY); if (v >= 0) return v;
	if (++nodes > lim){ ab = true; return false; }
	int ord[16]; int no = order(cand, B | FBc, W | FWc, ord); bool res = false;
	for (int i = 0; i < no && !res; i++){ if (dW(B | 1ull << ord[i], W)) res = true; if (ab) return false; }
	ttput(B, W, KEY, res);
	return res;
}
static bool dW(u64 B, u64 W){ // 白番
	if (ab) return false;
	u64 occ = B | W, mv = mvs(occ) & RM;
	u64 wthr, wrel; whiteInfo(B, W, wthr, wrel);
	if (wthr & mv) return false;           // 白の勝ち
	if (MODE == 1 && whiteDead(B)) return true;
	if (!mv) return false;                 // 偶奇から起きない(念のため失敗扱い)
	u64 bthr, brel; int balive = blackInfo(B, W, bthr, brel);
	u64 bp = bthr & mv, cand;
	if (bp & (bp - 1)) return true;
	if (MODE == 0 && !balive) return false;
	if (bp) cand = bp;
	else { cand = mv & ~(bthr >> 16); if (!cand) return true; /* 全部自殺手 */ if (IRR) cand = reduceIrr(cand, RM & ~occ, brel | wrel | plRel(B, W)); }
	int v = ttget(B, W, KEY); if (v >= 0) return v;
	if (++nodes > lim){ ab = true; return false; }
	int ord[16]; int no = order(cand, W | FWc, B | FBc, ord); bool res = true;
	for (int i = 0; i < no; i++){ if (!dB(B, W | 1ull << ord[i])){ res = false; break; } }
	if (ab) return false;
	ttput(B, W, KEY, res);
	return res;
}
// 文脈の構築。false = 開始時に白が (W ∪ FWc) で生きた筋を持つ(失敗)
static bool setup(u64 B, u64 W, int F){
	u64 occ = B | W; RM = FBc = FWc = 0;
	for (int col = 0; col < 16; col++){ u64 emp = colm(col) & ~occ; if (F >> col & 1){ FWc |= emp & EVENZ; FBc |= emp & ODDZ; } else RM |= emp; }
	KEY = (uint32_t)F | (uint32_t)MODE << 16;
	nb = nw = np = 0;
	for (int i = 0; i < NL; i++){ u64 L = LN[i];
		if (!(L & (W | FWc | FBc))) bl[nb++] = L;
		if (!(L & (B | FBc))){ u64 n = L & ~W & ~FWc; if (!n) return false; wl[nw] = L; wlN[nw] = n; nw++; }
		if (!(L & B)) pl[np++] = L; }
	return true;
}
static long long calls = 0, hits = 0, withCalls = 0;
static bool with(u64 B, u64 W, int F, long long limit){
	withCalls++;
	if (!setup(B, W, F)) return false;
	nodes = 0; lim = limit; ab = false;
	bool white = __builtin_popcountll(B | W) & 1;
	bool r = white ? dW(B, W) : dB(B, W); totalNodes += nodes;
	return r && !ab;
}
// D(F) の判定。mode 0 = 黒勝ち(BW)、1 = 白は勝てない(NL)。戻り値 0 = 不成立、1 = F=全偶数柱で成立、2 = F を縮めて成立
static int cert(u64 B, u64 W, int mode, int rmax, long long limit, int* fo = nullptr){
	calls++; MODE = mode;
	u64 occ = B | W; int even = 0;
	for (int col = 0; col < 16; col++){ int h = hgt(occ, col); if (h < 4 && h % 2 == 0) even |= 1 << col; }
	int F = even;
	for (int it = 0; it < 6; it++){ // FWc で白の筋が完成してしまう柱を F から外す
		u64 fw = 0, fb = 0; for (int col = 0; col < 16; col++) if (F >> col & 1){ fw |= colm(col) & ~occ & EVENZ; fb |= colm(col) & ~occ & ODDZ; }
		u64 WF = W | fw; bool ch = false;
		for (int i = 0; i < NL; i++){ u64 L = LN[i]; if ((L & (B | fb)) || (WF & L) != L) continue;
			for (int col = 0; col < 16; col++) if ((F >> col & 1) && (L & fw & colm(col))){ F &= ~(1 << col); ch = true; } }
		if (!ch) break;
	}
	auto rcount = [&](int f){ int n = 0; for (int col = 0; col < 16; col++) if (!(f >> col & 1)) n += 4 - hgt(occ, col); return n; };
	if (rcount(F) <= rmax && with(B, W, F, limit)){ hits++; if (fo) *fo = F; return F == even ? 1 : 2; }
	if (LVL < 1) return 0;
	for (int a = 0; a < 16; a++) if (F >> a & 1){ int f = F & ~(1 << a); if (rcount(f) > rmax) continue;
		if (with(B, W, f, limit)){ hits++; if (fo) *fo = f; return 2; } }
	if (LVL < 2) return 0;
	for (int a = 0; a < 16; a++) if (F >> a & 1) for (int b = a + 1; b < 16; b++) if (F >> b & 1){
		int f = F & ~(1 << a) & ~(1 << b); if (rcount(f) > rmax) continue;
		if (with(B, W, f, limit)){ hits++; if (fo) *fo = f; return 2; } }
	return 0;
}
} // namespace DC

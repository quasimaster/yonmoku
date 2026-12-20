// cf3.hpp : 証明書 C(F) の高速版(+ aftereven)。IDX = x + 4y + 16z。自己完結(board.hpp 不使用)。
// 初めの版と同じ F の候補順・同じ R ゲームの意味(AE=0 のとき)。変更点:
//   (1) 筋をその証明書で生きているものだけに絞った配列で、脅威マスを一括計算(76 本 × 着手ループをやめる)
//   (2) R ゲームの置換表を局面間で共有(キー = 黒石・白石・F・AE。値は (B,W,F,AE) だけで決まる)
//   (3) 無関係な柱の同一視(生きた筋・群に関係する空きマスが 1 つも無い R の柱は、どれに打っても同値 → 1 本だけ試す)
//   (4) 強制手(相手の置ける勝ちマス 1 個)、自殺手(真上が相手の勝ちマス)の除外
//   (5) AE=1: aftereven。白の群 G(黒石・FB を含まず、空きは FW か R、FW を 1 個以上含む)の R 部分が全部白石になったら、
//       G の FW の各柱で G のマスより上に黒の筋 L のマスがあるとき、L を黒にとって死んだ筋とみなす
//   (6) PRUNE=1: 外す候補の柱を「その柱の空きマスを通る生きた黒筋または白石入りの筋がある柱」に絞る(健全性には無関係)
#pragma once
#include <cstdint>
#include <cstdlib>
#include <cstring>
namespace CF {
typedef unsigned long long u64;
static u64 LN[76]; static int NL = 0;
static u64 CLc[64][7]; static int NCLc[64];
static const u64 EVENZ = 0x0000FFFF0000FFFFull, ODDZ = 0xFFFF0000FFFF0000ull;
static inline u64 colm(int c){ return 0x0001000100010001ull << c; }
static inline u64 mvs(u64 occ){ return (occ << 16 | 0xffffull) & ~occ; }
static inline int hgt(u64 occ, int col){ return __builtin_popcountll(occ & colm(col)); }
static void initLines(){
	if (NL) return;
	int dirs[13][3] = {{1,0,0},{0,1,0},{0,0,1},{1,1,0},{1,-1,0},{1,0,1},{1,0,-1},{0,1,1},{0,1,-1},{1,1,1},{1,1,-1},{1,-1,1},{1,-1,-1}};
	for (int x = 0; x < 4; x++) for (int y = 0; y < 4; y++) for (int z = 0; z < 4; z++) for (auto& d : dirs){
		int px = x - d[0], py = y - d[1], pz = z - d[2];
		if (px >= 0 && px < 4 && py >= 0 && py < 4 && pz >= 0 && pz < 4) continue;
		int ex = x + 3*d[0], ey = y + 3*d[1], ez = z + 3*d[2];
		if (ex < 0 || ex > 3 || ey < 0 || ey > 3 || ez < 0 || ez > 3) continue;
		u64 m = 0; for (int k = 0; k < 4; k++) m |= 1ull << ((x+k*d[0]) + 4*(y+k*d[1]) + 16*(z+k*d[2]));
		LN[NL++] = m;
	}
	for (int c = 0; c < 64; c++){ NCLc[c] = 0; for (int i = 0; i < NL; i++) if (LN[i] >> c & 1) CLc[c][NCLc[c]++] = LN[i]; }
}
// ---- 共有置換表 ----
struct TE { u64 b, w; uint32_t k; int32_t v; };
static TE* tt = nullptr; static u64 ttmask = 0;
static void ttInit(int bits){ free(tt); tt = (TE*)calloc(1ull << bits, sizeof(TE)); ttmask = (1ull << bits) - 1; }
static inline u64 hh(u64 b, u64 w, uint32_t k){ u64 x = b * 0x9E3779B97F4A7C15ull ^ (w + 0x632BE59BD9B4E019ull) * 0xC2B2AE3D27D4EB4Full ^ (u64)(k + 1) * 0xD6E8FEB86659FD93ull; x ^= x >> 31; x *= 0x94D049BB133111EBull; x ^= x >> 29; return x; }
static int SHARE = 1; static uint32_t gen = 1; // SHARE=0 なら呼び出しごとに世代を変える(局面間共有なし)
static inline int ttget(u64 b, u64 w, uint32_t k){ TE& e = tt[hh(b, w, k) & ttmask]; return (e.v && e.b == b && e.w == w && e.k == k) ? ((e.v >> 1) == (int)(gen & 0x3fffffff) || SHARE ? (e.v & 1) : -1) : -1; }
static inline void ttput(u64 b, u64 w, uint32_t k, int v){ TE& e = tt[hh(b, w, k) & ttmask]; e.b = b; e.w = w; e.k = k; e.v = (int)((gen & 0x3fffffff) << 1) | v; }

// ---- 1 回の証明書の文脈 ----
static int AE = 1, IRR = 1, PRUNE = 0, LVL = 2, VCFPRE = 1, VCFD = 8;
static inline bool winsAt(u64 b, int c){ for (int i = 0; i < NCLc[c]; i++) if ((b & CLc[c][i]) == CLc[c][i]) return true; return false; }
static inline u64 winCells(u64 b, u64 cells){ u64 w = 0; for (u64 t = cells; t; t &= t - 1){ int c = __builtin_ctzll(t); if (winsAt(b | 1ull << c, c)) w |= 1ull << c; } return w; }
// 実戦の黒番で、黒が連続リーチ(毎手、置ける勝ちマスを作り白は受けるだけ)で勝てるか。true なら黒必勝なので C(F) は必ず不成立。
static bool vcf(u64 B, u64 W, int d){
	u64 occ = B | W, mv = mvs(occ);
	if (winCells(B, mv)) return true;
	if (d <= 0 || winCells(W, mv)) return false;
	for (u64 t = mv; t; t &= t - 1){ int c = __builtin_ctzll(t); u64 b2 = B | 1ull << c, o2 = occ | 1ull << c, m2 = mvs(o2);
		if (c < 48 && winsAt(W | 1ull << (c + 16), c + 16)) continue;
		u64 th = winCells(b2, m2); if (!th) continue;
		if (th & (th - 1)) return true;
		int r = __builtin_ctzll(th); u64 w2 = W | 1ull << r; if (winsAt(w2, r)) continue;
		if (vcf(b2, w2, d - 1)) return true; }
	return false;
}
static u64 RM, FB, FW; static uint32_t KEY;
static int nb, nw, ng; static u64 bl[76], blN[76], wl[76], gR[76]; static int brs[77]; static u64 refpool[76 * 76];
static long long nodes, lim, totalNodes, deadStatic = 0, withRef = 0; static bool ab;

static inline bool refd(int i, u64 W){ for (int k = brs[i]; k < brs[i + 1]; k++) if (!(refpool[k] & ~W)) return true; return false; }
// 黒の生きた筋: 脅威マス(残り 1 マス)と関係マス。alive = 生きた筋の数
static inline int blackInfo(u64 B, u64 W, u64& thr, u64& rel){
	int alive = 0; thr = 0; rel = 0;
	for (int i = 0; i < nb; i++){ if (bl[i] & W) continue; if (brs[i + 1] > brs[i] && refd(i, W)) continue;
		u64 need = blN[i] & ~B; alive++; rel |= need; if (!(need & (need - 1))) thr |= need; }
	return alive;
}
static inline void whiteInfo(u64 B, u64 W, u64& thr, u64& rel){
	thr = 0; rel = 0;
	for (int i = 0; i < nw; i++){ if (wl[i] & B) continue; u64 need = wl[i] & ~W; rel |= need; if (!(need & (need - 1))) thr |= need; }
}
static inline void groupInfo(u64 B, u64 W, u64& act, u64& rel){
	act = 0; rel = 0;
	for (int g = 0; g < ng; g++){ if (gR[g] & B) continue; u64 m = gR[g] & ~W; rel |= m; if (m && !(m & (m - 1))) act |= m; }
}
// 無関係な柱(R の空きに関係マスが無い柱)は 1 本だけ残す
static inline u64 reduceIrr(u64 cand, u64 empR, u64 rel){
	bool kept = false; u64 out = cand;
	for (u64 t = cand & 0xffffffffffffffffull; t; ){ int c = __builtin_ctzll(t); int col = c & 15; u64 cm = colm(col); t &= ~cm;
		if ((cm & empR) & rel) continue;
		if (!kept) kept = true; else out &= ~cm; }
	return out;
}
static int ORDER = 1, WTT = 0;
// 手の順序: me の手 c の評価 = c を通る筋のうち、me に生きた筋 4^(me の石数) + 相手に生きた筋 4^(相手の石数)-1。
// me/op には FB を黒側に含めて渡す。FW は両者にとって死んだマス(黒は置けず、白の勝ちにも数えない)。
static inline int order(u64 cand, u64 me, u64 op, int* ord){
	int sc[16], n = 0;
	for (u64 t = cand; t; t &= t - 1){ int c = __builtin_ctzll(t); int s = 0;
		for (int i = 0; i < NCLc[c]; i++){ u64 L = CLc[c][i]; if (L & FW) continue;
			if (!(L & op)) s += 1 << (2 * __builtin_popcountll(L & me));
			if (!(L & me)) s += (1 << (2 * __builtin_popcountll(L & op))) - 1; }
		int j = n++; while (j && sc[j - 1] < s){ sc[j] = sc[j - 1]; ord[j] = ord[j - 1]; j--; } sc[j] = s; ord[j] = c; }
	return n;
}
static bool rgW(u64 B, u64 W);
static bool rgB(u64 B, u64 W){ // 黒番。true = 黒が (B∪FB) で生きた筋を完成できる
	if (ab) return true;
	u64 occ = B | W, mv = mvs(occ) & RM;
	if (!mv) return false;
	u64 bthr, brel; int alive = blackInfo(B, W, bthr, brel);
	if (bthr & mv) return true;
	if (!alive) return false;
	int v = ttget(B, W, KEY); if (v >= 0) return v;
	if (++nodes > lim){ ab = true; return true; }
	u64 wthr, wrel; whiteInfo(B, W, wthr, wrel);
	u64 wp = wthr & mv, cand; bool res = false;
	if (wp){ if (wp & (wp - 1)){ ttput(B, W, KEY, 0); return false; } cand = wp; }
	else {
		cand = mv & ~(wthr >> 16);
		if (IRR){ u64 ga = 0, grel = 0; if (ng) groupInfo(B, W, ga, grel); cand = reduceIrr(cand, RM & ~occ, brel | wrel | grel); }
	}
	int ord[16]; int no = ORDER ? order(cand, B | FB, W, ord) : 0;
	if (ORDER){ for (int i = 0; i < no && !res; i++) if (rgW(B | 1ull << ord[i], W)) res = true; }
	else {
	u64 p1 = cand & brel, p2 = cand & ~brel;
	for (u64 t = p1; t && !res; t &= t - 1){ int c = __builtin_ctzll(t); if (rgW(B | 1ull << c, W)) res = true; }
	for (u64 t = p2; t && !res; t &= t - 1){ int c = __builtin_ctzll(t); if (rgW(B | 1ull << c, W)) res = true; }
	}
	if (!ab) ttput(B, W, KEY, res);
	return res;
}
static bool rgW(u64 B, u64 W){ // 白番
	if (ab) return true;
	u64 occ = B | W, mv = mvs(occ) & RM;
	if (!mv) return false;
	u64 wthr, wrel; whiteInfo(B, W, wthr, wrel);
	if (wthr & mv) return false;
	u64 bthr, brel; int alive = blackInfo(B, W, bthr, brel);
	if (!alive) return false;
	u64 A = 0, grel = 0; if (ng) groupInfo(B, W, A, grel);
	u64 bp = bthr & mv, cand;
	if (bp){ if ((bp & (bp - 1)) && !(A & mv)) return true; cand = (bp | A) & mv; }
	else {
		cand = mv & ~((bthr >> 16) & ~A);
		if (IRR) cand = reduceIrr(cand, RM & ~occ, brel | wrel | grel);
	}
	if (!cand) return true;
	if (WTT){ int v = ttget(B, W, KEY); if (v >= 0) return v; }
	if (ORDER){ int ord[16]; int no = order(cand, W, B | FB, ord); bool res = true;
		for (int i = 0; i < no; i++){ if (!rgB(B, W | 1ull << ord[i])){ res = false; break; } if (ab) return true; }
		if (WTT && !ab) ttput(B, W, KEY, res);
		return res; }
	u64 p1 = cand & (bp | A), p2 = cand & ~(bp | A) & brel, p3 = cand & ~(bp | A) & ~brel;
	for (u64 t = p1; t; t &= t - 1){ int c = __builtin_ctzll(t); if (!rgB(B, W | 1ull << c)) return false; if (ab) return true; }
	for (u64 t = p2; t; t &= t - 1){ int c = __builtin_ctzll(t); if (!rgB(B, W | 1ull << c)) return false; if (ab) return true; }
	for (u64 t = p3; t; t &= t - 1){ int c = __builtin_ctzll(t); if (!rgB(B, W | 1ull << c)) return false; if (ab) return true; }
	return true;
}
// G の FW の各柱で、L がそれより上のマスを持つか
static inline bool aboveAll(u64 L, u64 gfw){
	for (u64 t = gfw; t; t &= t - 1){ int c = __builtin_ctzll(t); int col = c & 15; u64 above = colm(col) & ~((2ull << c) - 1); if (!(L & above)) return false; }
	return true;
}
// 文脈の構築。false = 開始時に黒が (B∪FB) で生きた筋を持つ(不成立)
static bool setup(u64 B, u64 W, int F){
	u64 occ = B | W; RM = FB = FW = 0;
	for (int col = 0; col < 16; col++){ u64 emp = colm(col) & ~occ; if (F >> col & 1){ FB |= emp & EVENZ; FW |= emp & ODDZ; } else RM |= emp; }
	KEY = (uint32_t)F | (uint32_t)AE << 16;
	ng = 0; u64 gfw[76];
	if (AE) for (int i = 0; i < NL; i++){ u64 L = LN[i]; if (L & (B | FB)) continue; if (!(L & FW)) continue; gR[ng] = L & RM; gfw[ng] = L & FW; ng++; }
	nb = 0; int rp = 0; brs[0] = 0;
	for (int i = 0; i < NL; i++){ u64 L = LN[i]; if (L & (W | FW)) continue;
		int st = rp; bool dead = false;
		for (int g = 0; g < ng; g++) if (aboveAll(L, gfw[g])){ if (!(gR[g] & ~W)){ dead = true; break; } refpool[rp++] = gR[g]; }
		if (dead){ rp = st; deadStatic++; continue; } if (rp > st) withRef++;
		u64 need = L & ~FB & ~B;
		if (!need) return false;
		bl[nb] = L; blN[nb] = L & ~FB; nb++; brs[nb] = rp; }
	nw = 0;
	for (int i = 0; i < NL; i++){ u64 L = LN[i]; if (L & (B | FB | FW)) continue; wl[nw++] = L; }
	// 群は、それが反駁する筋が 1 本も無ければ関係マスに数えない
	if (AE){ int k = 0; for (int g = 0; g < ng; g++){ bool used = false; for (int j = 0; j < rp && !used; j++) if (refpool[j] == gR[g]) used = true; if (used) gR[k++] = gR[g]; } ng = k; }
	return true;
}
static long long withCalls = 0, BUDGET = 0, remain = 0; // BUDGET>0: 1 回の cert 全体の R ノード上限(候補全部の合計)
static bool certWith(u64 B, u64 W, int F, long long limit){
	withCalls++;
	if (BUDGET && remain <= 0) return false;
	if (!setup(B, W, F)) return false;
	nodes = 0; lim = BUDGET && remain < limit ? remain : limit; ab = false; if (!SHARE) gen++;
	bool bw = rgB(B, W); totalNodes += nodes; remain -= nodes;
	return !bw && !ab;
}
static long long calls = 0, hitPlus = 0, hitF = 0;
// 戻り値 0=不成立 1=F=全偶数柱で成立 2=F を縮めて成立。xw.cpp の cert と同じ候補順
static int cert(u64 B, u64 W, int rmax, long long limit, int* fo = nullptr){
	calls++; remain = BUDGET;
	if (VCFPRE && vcf(B, W, VCFD)) return 0;
	u64 occ = B | W; int even = 0;
	for (int col = 0; col < 16; col++){ int h = hgt(occ, col); if (h < 4 && h % 2 == 0) even |= 1 << col; }
	int F = even;
	for (int it = 0; it < 4; it++){
		u64 fb = 0; for (int col = 0; col < 16; col++) if (F >> col & 1) fb |= colm(col) & ~occ & EVENZ;
		u64 BF = B | fb; bool ch = false;
		for (int i = 0; i < NL; i++) if ((BF & LN[i]) == LN[i]) for (int col = 0; col < 16; col++) if ((F >> col & 1) && (LN[i] & fb & colm(col))){ F &= ~(1 << col); ch = true; }
		if (!ch) break;
	}
	auto rcount = [&](int f){ int n = 0; for (int col = 0; col < 16; col++) if (!(f >> col & 1)) n += 4 - hgt(occ, col); return n; };
	if (F == even && certWith(B, W, F, limit)){ hitPlus++; if (fo) *fo = F; return 1; }
	if (rmax <= 0) return 0;
	int cmask = F; // 外す候補の柱
	if (PRUNE){
		u64 fw = 0, fb = 0; for (int col = 0; col < 16; col++) if (F >> col & 1){ fw |= colm(col) & ~occ & ODDZ; fb |= colm(col) & ~occ & EVENZ; }
		cmask = 0;
		for (int i = 0; i < NL; i++){ u64 L = LN[i]; bool bl_ = !(L & (W | fw)), wl_ = !(L & B) && (L & W);
			if (!bl_ && !wl_) continue;
			for (int col = 0; col < 16; col++) if ((F >> col & 1) && (L & colm(col) & ~occ)) cmask |= 1 << col; }
	}
	int cand[17], nc = 0; cand[nc++] = F;
	for (int col = 0; col < 16; col++) if (cmask >> col & 1) cand[nc++] = F & ~(1 << col);
	for (int i = (F == even ? 1 : 0); i < nc; i++){
		if (rcount(cand[i]) > rmax) continue;
		if (certWith(B, W, cand[i], limit)){ hitF++; if (fo) *fo = cand[i]; return 2; }
	}
	if (LVL < 2) return 0;
	for (int a = 0; a < 16; a++) if (cmask >> a & 1) for (int b = a + 1; b < 16; b++) if (cmask >> b & 1){
		int f = F & ~(1 << a) & ~(1 << b); if (rcount(f) > rmax) continue;
		if (certWith(B, W, f, limit)){ hitF++; if (fo) *fo = f; return 2; }
	}
	if (LVL < 3) return 0;
	for (int a = 0; a < 16; a++) if (cmask >> a & 1) for (int b = a + 1; b < 16; b++) if (cmask >> b & 1) for (int c = b + 1; c < 16; c++) if (cmask >> c & 1){
		int f = F & ~(1 << a) & ~(1 << b) & ~(1 << c); if (rcount(f) > rmax) continue;
		if (certWith(B, W, f, limit)){ hitF++; if (fo) *fo = f; return 2; }
	}
	return 0;
}
} // namespace CF

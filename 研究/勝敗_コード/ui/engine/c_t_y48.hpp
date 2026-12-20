#ifndef P1_ABTT
#define P1_ABTT 23
#endif
// 探索器 y48・zs5: 2 値の df-pn ソルバ(黒勝ちか否か / 白勝ちか否か を別々に証明する)。照合用の 3 値 αβ も持つ。
//   - 置換表は D4(xy 平面の 8 対称)で正規化、キーは盤面全体で照合(ハッシュ衝突なし)。4 way バケット、work 最小を置換。
//   - 即リーチ強制(相手の置ける勝ちマスが 1 個ならそこだけ、2 個以上なら負け)、自殺手(真上が相手の勝ちマス)除外。
//   - 56 石(57 手目)で静穏(双方とも置ける勝ちマスなし)なら atlas_canonical_compact_e8.bin で厳密判定(探索しない)。
//   - df-pn は 1+ε トリック(ε=1/4)、未展開葉の初期値は合法手数(OR: dn=手数, AND: pn=手数)。
//   - 直前に打った側が既に筋を完成していれば終局(手番側の負け)とする。
// 葉の証明書(環境変数で切り替える):
//   ZS_CF=1: ZS_CFFROM(既定 24)石以上の黒番局面で C(F)(cf3.hpp)が成立すれば「黒は勝てない」(反証)の葉。
//            ZS_CFRMAX(24) ZS_CFLVL(2) ZS_CFLIM(R ゲームのノード上限 20000) ZS_CFAE(1)。
//   ZS_D=1:  「黒勝ちか」(att=0)の問いで、ZS_DFROM(既定 24)石以上の白番の子局面に D(F)(dcf.hpp)の BW が成立すれば黒勝ち(証明)の葉。
//            「白勝ちか」(att=1)の問いで、NL が成立すれば「白は勝てない」(反証)の葉。ZS_DRMAX(20) ZS_DLVL(1) ZS_DLIM(5000)。
//   ZS_CFDPRE=1: 黒番の子でも C(F) の前に D(F) の BW を試し、成立すれば黒勝ちの葉にする。
//   ZS_LAZY=K: 葉の判定を子の生成時ではなく、その局面の df-pn の仕事量が K 以上になった展開時に行う。
//   ZS_CFNEC=1: C(F) を呼ぶ前に黒の連続リーチ(深さ 4)を調べ、あれば C(F) を呼ばない。
// 局面は列番号 c = x + 4y の 16 進文字列(黒から交互)。"-" は空盤。値は黒視点 +1/0/-1。
#include "../../../../code/common.hpp"
#include "../../../../code/board.hpp"
#include "atlas_compact_copy.hpp"
#include "dcf.hpp" // cf3.hpp を含む
#include <cstdint>
#include <cstring>
typedef unsigned long long u64; typedef uint32_t u32;
static u64 CL[64][7]; static int NCL[64];
static inline bool wins(u64 b, int c){ for (int i = 0; i < NCL[c]; i++) if ((b & CL[c][i]) == CL[c][i]) return true; return false; }
static inline int score(u64 me, u64 you, int c){
	int s = 0; for (int i = 0; i < NCL[c]; i++){ u64 m = CL[c][i];
		if (!(you & m)) s += 1 << (2 * __builtin_popcountll(me & m));
		if (!(me & m)) s += (1 << (2 * __builtin_popcountll(you & m))) - 1; }
	return s; }
static bool lastDone(u64 b){ for (int l = 0; l < LINES_NUM; l++) if ((b & LINES[l]) == LINES[l]) return true; return false; } // Z5: 筋完成済みか
static bool g_useAtlas = true;
static u64 atlasHits = 0;

// ================= 照合用 3 値 αβ(solver.cpp の solve をそのまま複製) =================
namespace AB {
static u64 nodes, nodeLimit; static bool aborted; static bool useAtlas = false; // 照合用は false(既存ソルバと同一)
}
static earlier::CompactAtlas* ATLAS = nullptr;
namespace AB {
struct E { u64 me, you; uint8_t v; };
static const int TTBITS = P1_ABTT; static E* TT; static uint8_t* TTM;
static inline u64 hsh(u64 a, u64 b){ u64 h = a * 0x9E3779B97F4A7C15ull ^ (b + 0xC2B2AE3D27D4EB4Full) * 0xFF51AFD7ED558CCDull; return (h ^ h >> 29) >> (64 - TTBITS); }
static bool (*vcfHook)(u64, u64) = nullptr; static int vcfMax = 50; static u64 vcfCalls = 0, vcfHits = 0;
static int solve(u64 me, u64 you, int alpha, int beta){
	if (++nodes > nodeLimit){ aborted = true; return 0; }
	u64 occ = me | you; u64 mv = (occ << 16 | 0xffffull) & ~occ;
	if (!mv) return 0;
	u64 oppwin = 0;
	for (u64 t = mv; t; t &= t - 1){ int c = __builtin_ctzll(t); u64 b = 1ull << c;
		if (wins(me | b, c)) return 1;
		if (wins(you | b, c)) oppwin |= b; }
	if (oppwin & (oppwin - 1)) return -1;
	u64 cand = oppwin ? oppwin : mv; u64 ok = 0;
	for (u64 t = cand; t; t &= t - 1){ int c = __builtin_ctzll(t);
		if (c < 48 && wins(you | 1ull << (c + 16), c + 16)) continue; ok |= 1ull << c; }
	if (!ok) return -1;
	if (__builtin_popcountll(occ) >= 63) return 0;
	if (useAtlas && !oppwin && __builtin_popcountll(occ) == 56) return ATLAS->evaluate_lazy(me, you);
	u64 h = hsh(me, you); E& e = TT[h]; int ttm = -1;
	if (e.me == me && e.you == you){ int f = e.v & 3, v = ((e.v >> 2) & 3) - 1; ttm = TTM[h];
		if (f == 1) return v; if (f == 2){ if (v >= beta) return v; if (v > alpha) alpha = v; } else if (f == 3){ if (v <= alpha) return v; if (v < beta) beta = v; } }
	if (vcfHook && __builtin_popcountll(occ) <= vcfMax){ vcfCalls++; if (vcfHook(me, you)){ vcfHits++; e.me = me; e.you = you; e.v = 1 | (1 + 1) << 2; TTM[h] = 0; return 1; } } // P1: 手番側の VCF = 手番側の勝ち(厳密値 +1)
	int mvs[16], sc[16], n = 0;
	for (u64 t = ok; t; t &= t - 1){ int c = __builtin_ctzll(t); mvs[n] = c; sc[n] = (c == ttm ? 1 << 30 : score(me, you, c)); n++; }
	for (int i = 1; i < n; i++){ int m = mvs[i], s = sc[i], j = i; while (j && sc[j-1] < s){ mvs[j] = mvs[j-1]; sc[j] = sc[j-1]; j--; } mvs[j] = m; sc[j] = s; }
	int best = -2, bm = mvs[0], a0 = alpha;
	for (int i = 0; i < n; i++){
		int v = -solve(you, me | 1ull << mvs[i], -beta, -alpha);
		if (aborted) return 0;
		if (v > best){ best = v; bm = mvs[i]; if (v > alpha) alpha = v; if (alpha >= beta) break; }
	}
	e.me = me; e.you = you; e.v = (best >= beta ? 2 : best <= a0 ? 3 : 1) | (best + 1) << 2; TTM[h] = bm;
	return best;
}
static void init(){ TT = (E*)calloc(1ull << TTBITS, sizeof(E)); TTM = (uint8_t*)calloc(1ull << TTBITS, 1); }
static void clear(){ memset(TT, 0, (1ull << TTBITS) * sizeof(E)); }
}

// ================= 終端判定(手番側視点: 1 勝, -1 負, 0 引分, 2 未定) =================
static int term(u64 me, u64 you, u64& ok){
	u64 occ = me | you; u64 mv = (occ << 16 | 0xffffull) & ~occ;
	if (!mv) return 0;
	u64 oppwin = 0;
	for (u64 t = mv; t; t &= t - 1){ int c = __builtin_ctzll(t); u64 b = 1ull << c;
		if (wins(me | b, c)) return 1;
		if (wins(you | b, c)) oppwin |= b; }
	if (oppwin & (oppwin - 1)) return -1;
	u64 cand = oppwin ? oppwin : mv; ok = 0;
	for (u64 t = cand; t; t &= t - 1){ int c = __builtin_ctzll(t);
		if (c < 48 && wins(you | 1ull << (c + 16), c + 16)) continue; ok |= 1ull << c; }
	if (!ok) return -1;
	int st = __builtin_popcountll(occ);
	if (st >= 63) return 0;
	if (ATLAS && g_useAtlas && st == 56 && !oppwin){ atlasHits++; return ATLAS->evaluate_lazy(me, you); } // 条件 C: 既勝者なし・双方とも置ける勝ちマスなし
	return 2;
}

// ================= D4 正規化 =================
static uint16_t SYM[8][65536];
static void init_sym(){
	for (int s = 0; s < 8; s++){
		int perm[16];
		for (int y = 0; y < 4; y++) for (int x = 0; x < 4; x++){
			int a = x, b = y; if (s & 4) swap(a, b); if (s & 1) a = 3 - a; if (s & 2) b = 3 - b;
			perm[x + 4 * y] = a + 4 * b; }
		for (int m = 0; m < 65536; m++){ int r = 0; for (int i = 0; i < 16; i++) if (m >> i & 1) r |= 1 << perm[i]; SYM[s][m] = r; }
	}
}
static inline u64 tf(int s, u64 b){ return (u64)SYM[s][b & 0xffff] | (u64)SYM[s][b >> 16 & 0xffff] << 16 | (u64)SYM[s][b >> 32 & 0xffff] << 32 | (u64)SYM[s][b >> 48] << 48; }
static inline void canon(u64 me, u64 you, u64& a, u64& b){
	a = me; b = you;
	for (int s = 1; s < 8; s++){ u64 x = tf(s, me), y = tf(s, you); if (x < a || (x == a && y < b)){ a = x; b = y; } }
}

// ================= 証明書 C(F) の葉 =================
namespace CFL {
static int on = 0, from = 24, rmax = 24, lvl = 2, ae = 1; static long long climit = 20000;
static u64 calls = 0, hits = 0, cacheHits = 0; static double secs = 0;
struct CE { u64 b, w; int8_t v; }; static CE* cache = nullptr; static const int CBITS = 20;
static void init(){ on = getenv("ZS_CF") ? atoi(getenv("ZS_CF")) : 0; if (getenv("ZS_CFFROM")) from = atoi(getenv("ZS_CFFROM")); if (getenv("ZS_CFRMAX")) rmax = atoi(getenv("ZS_CFRMAX"));
	if (getenv("ZS_CFLVL")) lvl = atoi(getenv("ZS_CFLVL")); if (getenv("ZS_CFLIM")) climit = atoll(getenv("ZS_CFLIM")); if (getenv("ZS_CFAE")) ae = atoi(getenv("ZS_CFAE")); if (getenv("ZS_CFBUD")) CF::BUDGET = atoll(getenv("ZS_CFBUD")); if (getenv("ZS_CFVCF")) CF::VCFPRE = atoi(getenv("ZS_CFVCF")); if (getenv("ZS_CFVCFD")) CF::VCFD = atoi(getenv("ZS_CFVCFD"));
	CF::initLines(); CF::ttInit(21); CF::LVL = lvl; CF::AE = ae; cache = (CE*)calloc(1u << CBITS, sizeof(CE)); }
// 黒番の局面 (B, W)。true = 白は負けない(C(F) 成立)
static bool holds(u64 B, u64 W){
	u64 h = (B * 0x9E3779B97F4A7C15ull ^ (W + 0x1234567ull) * 0xC2B2AE3D27D4EB4Full); h ^= h >> 29; CE& e = cache[h & ((1u << CBITS) - 1)];
	if (e.v && e.b == B && e.w == W){ cacheHits++; return e.v == 2; }
	calls++; auto t0 = chrono::steady_clock::now();
	bool r = CF::cert(B, W, rmax, climit) != 0;
	secs += chrono::duration<double>(chrono::steady_clock::now() - t0).count();
	if (r) hits++; e.b = B; e.w = W; e.v = r ? 2 : 1; return r;
}
}
// ================= 葉の判定のまとめ =================
namespace LEAF {
static int dnec = 0; static u64 dnecCut = 0;
static int Don = 0, Dfrom = 24, Drmax = 20, Dlvl = 1, dpre = 0, lazy = 0, nec = 0; static long long Dlim = 5000;
static u64 dcalls = 0, dhits = 0, necCut = 0, dpreHits = 0; static double dsecs = 0;
struct DE { u64 b, w; int8_t v; }; static DE* dcache = nullptr; static const int DBITS = 20;
static void init(){
	if (getenv("ZS_D")) Don = atoi(getenv("ZS_D")); if (getenv("ZS_DFROM")) Dfrom = atoi(getenv("ZS_DFROM")); if (getenv("ZS_DRMAX")) Drmax = atoi(getenv("ZS_DRMAX"));
	if (getenv("ZS_DLVL")) Dlvl = atoi(getenv("ZS_DLVL")); if (getenv("ZS_DLIM")) Dlim = atoll(getenv("ZS_DLIM")); if (getenv("ZS_CFDPRE")) dpre = atoi(getenv("ZS_CFDPRE"));
	if (getenv("ZS_LAZY")) lazy = atoi(getenv("ZS_LAZY")); if (getenv("ZS_CFNEC")) nec = atoi(getenv("ZS_CFNEC")); if (getenv("ZS_DNEC")) dnec = atoi(getenv("ZS_DNEC"));
	CF::initLines(); DC::ttInit(21); DC::LVL = Dlvl; dcache = (DE*)calloc(1u << DBITS, sizeof(DE)); }
// D(F) の判定(キャッシュつき)。mode 0 = BW(黒勝ち), 1 = NL(白は勝てない)
static bool D(u64 B, u64 W, int mode){
	u64 h = (B * 0x9E3779B97F4A7C15ull ^ (W + 0x7654321ull) * 0xC2B2AE3D27D4EB4Full) + mode; h ^= h >> 29; DE& e = dcache[h & ((1u << DBITS) - 1)];
	if (e.v && e.b == B && e.w == W && ((e.v >> 2) & 1) == mode) return (e.v & 3) == 2;
	// D(F) 不成立の安い十分条件: 白番で白に連続リーチ(深さ 4)があれば白必勝なので BW も NL も成り立たない
	if (dnec && (__builtin_popcountll(B | W) & 1) && CF::vcf(W, B, 4)){ dnecCut++; e.b = B; e.w = W; e.v = 1 | mode << 2; return false; }
	dcalls++; auto t0 = chrono::steady_clock::now();
	bool r = DC::cert(B, W, mode, Drmax, Dlim) != 0;
	dsecs += chrono::duration<double>(chrono::steady_clock::now() - t0).count();
	if (r) dhits++; e.b = B; e.w = W; e.v = (r ? 2 : 1) | mode << 2; return r;
}
// C(F) 不成立の安い十分条件(黒番)。true = 黒必勝が分かったので C(F) は必ず不成立
static bool necFail(u64 B, u64 W){
	if ((nec & 1) && CF::vcf(B, W, 4)){ necCut++; return true; }
	return false;
}
// 子局面 (me = 手番側, you) の葉の値。手番側視点 1/0/-1、未定 2(term と同じ約束)。att = 攻め側の色
static int eval(u64 me, u64 you, int att){
	int st = __builtin_popcountll(me | you); bool blackToMove = !(st & 1);
	u64 B = blackToMove ? me : you, W = blackToMove ? you : me;
	if (att == 0){
		if (Don && st >= Dfrom && (!blackToMove || dpre) && D(B, W, 0)){ if (blackToMove) dpreHits++; return blackToMove ? 1 : -1; } // 黒勝ち(証明)
		if (CFL::on && blackToMove && st >= CFL::from){
			if (nec && necFail(B, W)) return 2;
			if (CFL::holds(B, W)) return 0; } // 黒は勝てない(反証)
	} else {
		if (Don && st >= Dfrom && D(B, W, 1)) return 0; // 白は勝てない(反証)
	}
	return 2;
}
}

// ================= 脅威列(VCF)。手番側 me が「置けるリーチを作る手」だけで勝てるか =================
// 健全性: true を返すのは、me の各手に対する you の応手を全部調べた(強制の 1 手、ほかの手は次に me が勝ちマスに置く)ときだけ。
//  - me に置ける勝ちマスがあれば勝ち。you に置ける勝ちマスが 2 個以上なら失敗、1 個なら me はそこにしか打てない。
//  - me の手 c: 真上が you の勝ちマスなら不可。打った後の me の置ける勝ちマス th が 0 個なら列はそこで終わり(失敗)、2 個以上なら勝ち、
//    1 個 r なら you は r に打つしかない(you に即勝ちは無いことを上で確かめてある)。その後は再帰(you の r がリーチを作る場合、r の真上が me の勝ちマスの場合も再帰の先頭で扱う)。
//  false は「VCF では見つからない」だけで、何も主張しない。
namespace VC {
static int nm = 0, nmv = 2; static u64 nmHit = 0; static int la = 0; static u64 laEv = 0, laHit = 0, la2Hit = 0; static int on = 0; static long long BUD = 2000; static u64 calls = 0, hits = 0, nodesTot = 0, aborts = 0; static double secs = 0; static int timing = 0;
static long long bud; static bool ab;
struct TE { u64 me, you; }; static TE* tt = nullptr; static int TB = 20; // you の最上位ビットは使わないので、結果は別配列
static uint8_t* tv = nullptr;
static void init(){ if (getenv("P1_VCF")) on = atoi(getenv("P1_VCF")); if (getenv("P1_LA")) la = atoi(getenv("P1_LA")); if (getenv("P1_NMV")) nmv = atoi(getenv("P1_NMV")); if (getenv("P1_CFG")){ nm = atoi(getenv("P1_CFG")) & 3; if (nm & 2) la = 1; } if (getenv("P1_VCFBUD")) BUD = atoll(getenv("P1_VCFBUD")); if (getenv("P1_VCFTB")) TB = atoi(getenv("P1_VCFTB")); if (getenv("P1_VCFTIME")) timing = atoi(getenv("P1_VCFTIME"));
	if (on){ tt = (TE*)calloc(1ull << TB, sizeof(TE)); tv = (uint8_t*)calloc(1ull << TB, 1); } }
static inline u64 wcAll(u64 b, u64 o){ u64 w = 0; for (int l = 0; l < LINES_NUM; l++){ u64 L = LINES[l]; if (o & L) continue; u64 r = L & ~b; if (r && !(r & (r - 1))) w |= r; } return w; }
static inline u64 wcAdd(u64 b, u64 o, int c){ u64 w = 0; for (int i = 0; i < NCL[c]; i++){ u64 L = CL[c][i]; if (o & L) continue; u64 r = L & ~b; if (r && !(r & (r - 1))) w |= r; } return w; }
static bool rec(u64 me, u64 you, u64 wm, u64 wy){
	u64 occ = me | you, mv = (occ << 16 | 0xffffull) & ~occ;
	if (wm & mv) return true;
	u64 ow = wy & mv; if (ow & (ow - 1)) return false;
	if (!mv) return false;
	u64 h = me * 0x9E3779B97F4A7C15ull ^ (you + 0x632BE59BD9B4E019ull) * 0xC2B2AE3D27D4EB4Full; h ^= h >> 29; h &= (1ull << TB) - 1;
	if (tv[h] && tt[h].me == me && tt[h].you == you) return tv[h] == 1;
	if (--bud < 0){ ab = true; return false; }
	nodesTot++;
	u64 cand = ow ? ow : mv; bool res = false;
	for (u64 t = cand; t; t &= t - 1){ int c = __builtin_ctzll(t); u64 b = 1ull << c;
		if (c < 48 && (wy >> (c + 16) & 1)) continue;
		u64 me2 = me | b, occ2 = occ | b, mv2 = (occ2 << 16 | 0xffffull) & ~occ2;
		u64 wm2 = (wm | wcAdd(me2, you, c)) & ~occ2; u64 th = wm2 & mv2; if (!th) continue;
		if (th & (th - 1)){ res = true; break; }
		int r = __builtin_ctzll(th); u64 you2 = you | th; u64 occ3 = occ2 | th;
		u64 wy2 = ((wy & ~b) | wcAdd(you2, me2, r)) & ~occ3;
		if (rec(me2, you2, wm2 & ~th, wy2)){ res = true; break; }
		if (ab) return false; }
	if (res || !ab){ tt[h].me = me; tt[h].you = you; tv[h] = res ? 1 : 2; }
	return res;
}
// 手番側 me に VCF の勝ちがあるか
static bool win(u64 me, u64 you){
	calls++; bud = BUD; ab = false; bool r;
	if (timing){ auto t0 = chrono::steady_clock::now(); r = rec(me, you, wcAll(me, you) & ~(me | you), wcAll(you, me) & ~(me | you)); secs += chrono::duration<double>(chrono::steady_clock::now() - t0).count(); }
	else r = rec(me, you, wcAll(me, you) & ~(me | you), wcAll(you, me) & ~(me | you));
	if (r) hits++; if (ab) aborts++; return r;
}
}
namespace VT {
static int on = 0, L = 2; static long long K = 16, BUD = 300; static u64 calls = 0, hits = 0, nodesTot = 0; static double secs = 0;
static long long bud; static bool ab;
struct TE { u64 me, you; int8_t v; }; static TE* tt = nullptr; static const int TB = 18; // v: 0 無し, 1 勝ち, -(d+1) = 深さ d まで調べて見つからず(打ち切りなし)
static void init(){ if (getenv("P1_VCT")) on = atoi(getenv("P1_VCT")); if (getenv("P1_VCTL")) L = atoi(getenv("P1_VCTL")); if (getenv("P1_VCTK")) K = atoll(getenv("P1_VCTK")); if (getenv("P1_VCTBUD")) BUD = atoll(getenv("P1_VCTBUD"));
	if (on){ tt = (TE*)calloc(1ull << TB, sizeof(TE)); if (!VC::on){ fprintf(stderr, "P1_VCT needs P1_VCF\n"); exit(1); } } }
static bool rec(u64 me, u64 you, int d){
	if (VC::win(me, you)) return true; // 即勝ちを含む
	if (d <= 0) return false;
	u64 occ = me | you, mv = (occ << 16 | 0xffffull) & ~occ; if (!mv) return false;
	u64 h = me * 0x9E3779B97F4A7C15ull ^ (you + 0x2545F4914F6CDD1Dull) * 0xC2B2AE3D27D4EB4Full; h ^= h >> 29; h &= (1ull << TB) - 1;
	if (tt[h].v && tt[h].me == me && tt[h].you == you){ if (tt[h].v == 1) return true; if (-tt[h].v - 1 >= d) return false; }
	if (--bud < 0){ ab = true; return false; }
	nodesTot++;
	u64 wy = VC::wcAll(you, me) & ~occ, ow = wy & mv; if (ow & (ow - 1)) return false;
	u64 cand = ow ? ow : mv; bool res = false;
	for (u64 t = cand; t && !res; t &= t - 1){ int c = __builtin_ctzll(t); u64 b = 1ull << c;
		if (c < 48 && (wy >> (c + 16) & 1)) continue;
		u64 me2 = me | b, occ2 = occ | b, mv2 = (occ2 << 16 | 0xffffull) & ~occ2; if (!mv2) continue;
		if (VC::win(you, me2)) continue;   // 相手に VCF(即勝ちを含む)
		if (!VC::win(me2, you)) continue;  // 脅しになっていない手は調べない(探索を絞るだけ。健全性には関係しない)
		bool all = true;
		for (u64 t2 = mv2; t2 && all; t2 &= t2 - 1){ u64 r = t2 & -t2; if (!rec(me2, you | r, d - 1)) all = false; if (ab) return false; }
		if (all) res = true; }
	if (res){ tt[h].me = me; tt[h].you = you; tt[h].v = 1; }
	else if (!ab && !(tt[h].v == 1)){ tt[h].me = me; tt[h].you = you; tt[h].v = (int8_t)(-(d + 1)); }
	return res;
}
static bool win(u64 me, u64 you, int d, long long budget){ calls++; bud = budget; ab = false; bool r = rec(me, you, d); if (r) hits++; return r; }
static u64* mark = nullptr; static const int MB = 20;
static bool tried(u64 a, u64 b, int att, int lvl){ if (!mark) mark = (u64*)calloc(1u << MB, sizeof(u64)); u64 h = a * 0x9E3779B97F4A7C15ull ^ b * 0xC2B2AE3D27D4EB4Full ^ (u64)(att * 8 + lvl + 1) * 0xD6E8FEB86659FD93ull; h ^= h >> 31; u64 k = h | 1; u64& m = mark[(h >> 7) & ((1u << MB) - 1)]; if (m == k) return true; m = k; return false; }
}
// ================= df-pn =================
namespace PN {
static const u32 INF = 0x3fffffff;
struct E { u64 a, b; u32 pn, dn; u32 work; u32 att; };
static int TTBITS = 23; static E* TT; static u64 mask;
static u64 nodes, evals, abnodes, nodeLimit; static bool aborted; static int LEAFAB = 99; static int INITMODE = 0; static bool STORELEAF = true; static u64 ABBUD = 5000, abSolved = 0;
static int ATT; // 攻め側の色 0=黒 1=白
static chrono::steady_clock::time_point deadline = chrono::steady_clock::time_point::max(); static bool timeout = false;
static inline u64 hsh(u64 a, u64 b){ u64 h = a * 0x9E3779B97F4A7C15ull ^ (b + 0xC2B2AE3D27D4EB4Full) * 0xFF51AFD7ED558CCDull; return (h ^ h >> 31); } // 攻め側は含めない(同じバケットに両方の問いが入り、相互利用できる)
static u64 crossHits; static int DLZ = 0, ABLZ = 0; static u64 abCalls = 0; static double abSecs = 0;
// 同じ攻め側の値、無ければ「もう一方の攻め側が勝ち(証明済)」→ こちらは反証済、を返す
static bool lookup(u64 a, u64 b, u32& pn, u32& dn){
	E* bk = TT + ((hsh(a, b) & mask) & ~3ull); bool cross = false;
	for (int i = 0; i < 4; i++) if (bk[i].a == a && bk[i].b == b && (bk[i].pn | bk[i].dn)){
		if ((int)bk[i].att == ATT){ pn = bk[i].pn; dn = bk[i].dn; return true; }
		if (bk[i].pn == 0) cross = true; }
	if (cross){ pn = INF; dn = 0; crossHits++; return true; }
	return false;
}
static void store(u64 a, u64 b, u32 pn, u32 dn, u32 work){
	E* bk = TT + ((hsh(a, b) & mask) & ~3ull); E* r = nullptr;
	for (int i = 0; i < 4; i++) if (bk[i].a == a && bk[i].b == b && (int)bk[i].att == ATT){ r = bk + i; break; }
	if (!r){ r = bk; for (int i = 1; i < 4; i++){
		bool pr = bk[i].pn == 0 || bk[i].dn == 0, prr = r->pn == 0 || r->dn == 0; // 解けた局面を少し優先して残す
		u64 wi = (u64)bk[i].work * (pr ? 4 : 1), wr = (u64)r->work * (prr ? 4 : 1);
		if (wi < wr) r = bk + i; } }
	r->a = a; r->b = b; r->att = ATT; r->pn = pn; r->dn = dn; r->work = work;
}
static inline u32 sat(u64 x){ return x >= INF ? INF : (u32)x; }
static u32 workOf(u64 a, u64 b){ E* bk = TT + ((hsh(a, b) & mask) & ~3ull); for (int i = 0; i < 4; i++) if (bk[i].a == a && bk[i].b == b && (int)bk[i].att == ATT) return bk[i].work; return 0; }
// 遅延判定を 1 局面・1 攻め側につき 1 回にするための印
static u64* lazyMark = nullptr; static const int LMBITS = 20;
static bool triedLazy(u64 a, u64 b){ if (!lazyMark) lazyMark = (u64*)calloc(1u << LMBITS, sizeof(u64)); u64 h = a * 0x9E3779B97F4A7C15ull ^ b * 0xC2B2AE3D27D4EB4Full ^ (u64)(ATT + 1) * 0xD6E8FEB86659FD93ull; h ^= h >> 31; u64 k = h | 1; u64& m = lazyMark[(h >> 7) & ((1u << LMBITS) - 1)]; if (m == k) return true; m = k; return false; }
// 葉の値: me=手番側, isOR=手番側が攻め側
static void leafpd(int v, bool isOR, u64 ok, u32& pn, u32& dn){
	if (v == 2){ u32 k = INITMODE == 0 ? __builtin_popcountll(ok) : INITMODE == 1 ? 1 : (__builtin_popcountll(ok) + 1) / 2; if (isOR){ pn = 1; dn = k; } else { pn = k; dn = 1; } return; }
	bool attWin = isOR ? (v == 1) : (v == -1);
	if (attWin){ pn = 0; dn = INF; } else { pn = INF; dn = 0; }
}
// node (me,you) は未終端(ok 非空)。thpn/thdn を超えるまで展開。戻り値 work
static u32 mid(u64 me, u64 you, u64 ok, bool isOR, u32 thpn, u32 thdn, u32& opn, u32& odn){
	nodes++;
	if (nodes > nodeLimit){ aborted = true; }
	if (LEAF::lazy){ u64 la, lb; canon(me, you, la, lb); if (workOf(la, lb) >= (u32)LEAF::lazy && !triedLazy(la, lb)){ int lv = LEAF::eval(me, you, ATT);
		if (lv != 2){ bool attWin = isOR ? (lv == 1) : (lv == -1); if (attWin){ opn = 0; odn = INF; } else { opn = INF; odn = 0; } return 1; } } }
	if ((nodes & 15) == 0 && chrono::steady_clock::now() > deadline){ aborted = true; timeout = true; }
	if (DLZ){ int lv = LEAF::eval(me, you, ATT); // P1: 遅らせた D(F)(キャッシュがあるので再訪は安い)
		if (lv != 2){ bool aw = isOR ? (lv == 1) : (lv == -1); if (aw){ opn = 0; odn = INF; } else { opn = INF; odn = 0; } return 1; } }
	if (ABLZ && __builtin_popcountll(me | you) >= LEAFAB){ u64 qa, qb; canon(me, you, qa, qb);
		if (!VT::tried(qa, qb, ATT, 7)){ auto abt0 = chrono::steady_clock::now(); abCalls++;
			u64 n0 = AB::nodes; AB::nodeLimit = n0 + ABBUD; AB::aborted = false; bool sv = AB::useAtlas; AB::useAtlas = ATLAS != nullptr;
			int r = isOR ? AB::solve(me, you, 0, 1) : AB::solve(me, you, -1, 0); bool done = !AB::aborted;
			AB::useAtlas = sv; abnodes += AB::nodes - n0; abSecs += chrono::duration<double>(chrono::steady_clock::now() - abt0).count();
			if (done){ abSolved++; bool aw = isOR ? (r >= 1) : (r <= -1); if (aw){ opn = 0; odn = INF; } else { opn = INF; odn = 0; } return 1; } } }

	if (VT::on && (isOR ? (VT::on & 1) : (VT::on & 2))){ // P1: 手番側の VCT(仕事量に応じて段階的に)
		u64 va, vb; canon(me, you, va, vb); u32 w = workOf(va, vb); long long th = VT::K, bd = VT::BUD;
		for (int lv = 0; lv < VT::L; lv++, th *= 8, bd *= 8){ if ((long long)w < th) break; if (VT::tried(va, vb, ATT, lv)) continue;
			if (VT::win(me, you, 1 + lv, bd)){ if (isOR){ opn = 0; odn = INF; } else { opn = INF; odn = 0; } return 1; } } }

	int n = 0; u64 ca[16], cb[16], cme[16], cyou[16];
	u32 cpn[16], cdn[16]; u64 cok[16]; int cv[16];
	int ord[16], osc[16], no = 0;
	for (u64 t = ok; t; t &= t - 1){ int c = __builtin_ctzll(t); int sc = score(me, you, c); int j = no++; while (j && osc[j-1] < sc){ ord[j] = ord[j-1]; osc[j] = osc[j-1]; j--; } ord[j] = c; osc[j] = sc; }
	for (int oi = 0; oi < no; oi++){ int c = ord[oi];
		cme[n] = you; cyou[n] = me | 1ull << c; canon(cme[n], cyou[n], ca[n], cb[n]);
		cok[n] = 0; cv[n] = 9; // 9 = 未計算(置換表に値がある子は term を遅らせる)
		if (lookup(ca[n], cb[n], cpn[n], cdn[n])){}
		else { cv[n] = term(cme[n], cyou[n], cok[n]); evals++;
			if (cv[n] == 2 && VC::on && ((VC::on & 1) || isOR) && ((VC::on & 2) || !isOR) && VC::win(cme[n], cyou[n])) cv[n] = 1; // P1: 子の手番側に VCF(bit0: 攻め側が手番の子、bit1: 守り側が手番の子)
			int lak = -1;
			int nmv = 0; if (cv[n] == 2 && VC::nm && VC::win(cyou[n], cme[n])){ nmv = 1; VC::nmHit++; }
			if (cv[n] == 2 && VC::la && (!(VC::nm & 2) || nmv)){ // P1: 子の 1 手先読み。子の手番側 = cme[n]。子の手番側が攻め側なのは !isOR のとき
				bool cAtt = !isOR; int k = 0; bool good = false;
				for (u64 t2 = cok[n]; t2; t2 &= t2 - 1){ int c2 = __builtin_ctzll(t2); u64 gm = cyou[n], gy = cme[n] | 1ull << c2, gok = 0; int gv = term(gm, gy, gok); VC::laEv++;
					if (gv == 2 && VC::win(gm, gy)) gv = 1;
					if (gv == 2 && VC::la >= 2){ // 2 手先: 孫の手番側のどの手にも、子の手番側の即勝ちか VCF があれば、孫は手番側の負け
						bool all = true; for (u64 t3 = gok; t3 && all; t3 &= t3 - 1){ int c3 = __builtin_ctzll(t3); u64 hm = gy, hy = gm | 1ull << c3, hok = 0; int hv = term(hm, hy, hok); VC::laEv++;
							if (hv == 2 && VC::win(hm, hy)) hv = 1; if (hv != 1) all = false; }
						if (all){ gv = -1; VC::la2Hit++; } }
					if (gv == -1 || (gv == 0 && !cAtt)){ good = true; break; } // 子の手番側の目的が達せられる手(攻め側なら勝ち、守り側なら負けない)
					if (gv == 2) k++; }
				if (good){ cv[n] = cAtt ? 1 : 0; VC::laHit++; }
				else if (k == 0){ cv[n] = -1; VC::laHit++; } // どの手も駄目(攻め側の子: 勝てない。守り側の子: 全部負け)
				else lak = k; }
			if (cv[n] == 2 && !LEAF::lazy && !DLZ){ int lv = LEAF::eval(cme[n], cyou[n], ATT); if (lv != 2) cv[n] = lv; } // C(F)・D(F) の葉
			if (cv[n] == 2 && !ABLZ && __builtin_popcountll(cme[n] | cyou[n]) >= LEAFAB){ // 浅い部分木は αβ で厳密に解いて葉にする
				// 2 値の窓で αβ(予算 ABBUD ノード)。子の手番側が攻め側なら「>=1 か」、守り側なら「<=-1 か」だけを問う
				auto abt0 = chrono::steady_clock::now(); abCalls++; u64 n0 = AB::nodes; AB::nodeLimit = n0 + ABBUD; AB::aborted = false; bool sv = AB::useAtlas; AB::useAtlas = ATLAS != nullptr;
				bool childAtt = isOR ? false : true; // 子の手番側 = 親の相手
				int r = childAtt ? AB::solve(cme[n], cyou[n], 0, 1) : AB::solve(cme[n], cyou[n], -1, 0);
				if (!AB::aborted){ abSolved++;
					if (childAtt) cv[n] = r >= 1 ? 1 : -1;      // -1 は「攻め側が勝てない」の代用(leafpd で反証になる)
					else cv[n] = r <= -1 ? -1 : 1; }            //  1 は「攻め側が勝てない」の代用
				AB::useAtlas = sv; abnodes += AB::nodes - n0; abSecs += chrono::duration<double>(chrono::steady_clock::now() - abt0).count(); }
			leafpd(cv[n], !isOR, cok[n], cpn[n], cdn[n]); if (cv[n] == 2 && lak > 0){ if (!isOR){ cpn[n] = 1; cdn[n] = lak; } else { cpn[n] = lak; cdn[n] = 1; } } if (cv[n] == 2 && nmv && (VC::nm & 1)){ if (!isOR){ if (cdn[n] > (u32)VC::nmv) cdn[n] = VC::nmv; } else { if (cpn[n] > (u32)VC::nmv) cpn[n] = VC::nmv; } } if (cv[n] != 2 || STORELEAF) store(ca[n], cb[n], cpn[n], cdn[n], 1); }
		n++; }
	u64 work = 1;
	while (true){
		u64 pn, dn; int best = -1; u32 b1 = INF + 1, b2 = INF + 1; // OR: pn 最小, AND: dn 最小
		if (isOR){ pn = INF; dn = 0; for (int i = 0; i < n; i++){ dn += cdn[i]; if (cpn[i] < b1){ b2 = b1; b1 = cpn[i]; best = i; } else if (cpn[i] < b2) b2 = cpn[i]; } pn = b1; }
		else { dn = INF; pn = 0; for (int i = 0; i < n; i++){ pn += cpn[i]; if (cdn[i] < b1){ b2 = b1; b1 = cdn[i]; best = i; } else if (cdn[i] < b2) b2 = cdn[i]; } dn = b1; }
		opn = sat(pn); odn = sat(dn);
		if (opn >= thpn || odn >= thdn || aborted) break;
		u32 cthpn, cthdn;
		auto eps = [](u32 x)->u32{ u64 y = (u64)x + x / 4 + 1; return sat(y); };
		if (isOR){ cthpn = min(thpn, eps(b2 > INF ? INF : b2)); cthdn = sat((u64)thdn - odn + cdn[best]); }
		else { cthdn = min(thdn, eps(b2 > INF ? INF : b2)); cthpn = sat((u64)thpn - opn + cpn[best]); }
		if (cv[best] == 9){ cv[best] = term(cme[best], cyou[best], cok[best]); evals++; }
		u32 w = mid(cme[best], cyou[best], cok[best], !isOR, cthpn, cthdn, cpn[best], cdn[best]);
		work += w;
		store(ca[best], cb[best], cpn[best], cdn[best], w);
	}
	return sat(work);
}
static void init(int bits){ TTBITS = bits; TT = (E*)calloc(1ull << TTBITS, sizeof(E)); mask = (1ull << TTBITS) - 1; }
static void clear(){ memset(TT, 0, (1ull << TTBITS) * sizeof(E)); }
// 攻め側 att が勝つか: 1 証明, 0 反証, -1 打ち切り
static int prove(u64 me, u64 you, int att, u64 limit){
	ATT = att; aborted = false; nodeLimit = limit;
	int stones = __builtin_popcountll(me | you); bool isOR = ((stones & 1) == att);
	u64 ok = 0; int v = lastDone(you) ? -1 : term(me, you, ok); // Z5 修正
	if (v != 2){ bool aw = isOR ? v == 1 : v == -1; return aw ? 1 : 0; }
	if (VC::on && (isOR ? (VC::on & 1) : (VC::on & 2)) && VC::win(me, you)) return isOR ? 1 : 0; // P1: 根の VCF
	{ int lv = LEAF::eval(me, you, att); if (lv != 2){ bool aw = isOR ? lv == 1 : lv == -1; return aw ? 1 : 0; } }
	u64 a, b; canon(me, you, a, b);
	u32 pn = 1, dn = 1;
	if (lookup(a, b, pn, dn)){ if (pn == 0) return 1; if (dn == 0) return 0; }
	while (true){
		u32 w = mid(me, you, ok, isOR, INF, INF, pn, dn);
		store(a, b, pn, dn, w);
		if (pn == 0) return 1; if (dn == 0) return 0; if (aborted) return -1;
	}
}
}

// ================= 局面ユーティリティ =================
static bool parse(const string& s, u64& me, u64& you){ // 戻り: 手番側 me
	me = you = 0; if (s == "-") return true;
	for (char ch : s){ int c = isdigit(ch) ? ch - '0' : tolower(ch) - 'a' + 10; if (c < 0 || c > 15) return false;
		u64 occ = me | you; int z = 0; while (z < 4 && (occ >> (c + 16 * z) & 1)) z++; if (z == 4) return false;
		me |= 1ull << (c + 16 * z); swap(me, you); }
	return true;
}
struct Res { int v; double t; u64 nodes; bool ok; };
// 黒視点の 3 値
static bool g_refAtlas = false;
static Res solve_ab(u64 me, u64 you, u64 lim){
	if (lastDone(you)){ int st0 = __builtin_popcountll(me | you); return { (st0 & 1) ? 1 : -1, 0, 0, true }; } // Z5 修正: 直前の手で終局済み
	AB::clear(); AB::useAtlas = g_refAtlas && ATLAS; AB::nodes = 0; AB::nodeLimit = lim; AB::aborted = false;
	auto t0 = chrono::steady_clock::now(); int v = AB::solve(me, you, -1, 1);
	double t = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
	int st = __builtin_popcountll(me | you); if (st & 1) v = -v;
	return { v, t, AB::nodes, !AB::aborted };
}
// 2 つの問い(手番側が勝つか / 相手が勝つか)を予算倍々で交互に進める。置換表は共有し、一方の証明は他方の反証に使う
static int g_guess = 0; static double g_tlim = 280;
static Res solve_pn(u64 me, u64 you, u64 lim, int* order = nullptr){
	if (lastDone(you)){ int st0 = __builtin_popcountll(me | you); return { (st0 & 1) ? 1 : -1, 0, 0, true }; } // Z5 修正: 直前の手で終局済み(黒視点)
	PN::clear(); AB::clear(); PN::nodes = PN::evals = PN::abnodes = 0; PN::crossHits = 0; PN::timeout = false;
	auto t0 = chrono::steady_clock::now();
	int st = __builtin_popcountll(me | you); int mover = st & 1; // 0 黒
	Res r{0, 0, 0, false}; int res[2] = {-1, -1}; // [攻め側色]
	PN::deadline = t0 + chrono::milliseconds((long long)(g_tlim * 1000));
	if (g_guess != 0){ // 予想勝者を先に全予算で(外れたらもう一方)
		int first = g_guess > 0 ? 0 : 1;
		for (int k = 0; k < 2; k++){ int att = k == 0 ? first : 1 - first;
			res[att] = PN::prove(me, you, att, lim);
			if (res[att] == 1){ r.v = att == 0 ? 1 : -1; r.ok = true; goto done; }
			if (res[att] == -1) goto done; }
		r.v = 0; r.ok = true; goto done;
	}
	for (u64 L = 20000; ; L *= 2){
		for (int k = 0; k < 2; k++){ int att = k == 0 ? mover : 1 - mover; if (res[att] != -1) continue;
			u64 cap = min(lim, PN::nodes + L); res[att] = PN::prove(me, you, att, cap);
			if (res[att] == 1){ r.v = att == 0 ? 1 : -1; r.ok = true; goto done; } }
		if (res[0] == 0 && res[1] == 0){ r.v = 0; r.ok = true; goto done; }
		if (PN::nodes >= lim || PN::timeout) goto done;
	}
done:
	r.t = chrono::duration<double>(chrono::steady_clock::now() - t0).count(); r.nodes = PN::nodes + PN::evals + PN::abnodes;
	return r;
}
static string g_lastseq;
static bool randpos(mt19937& g, int N, u64& me, u64& you){
	g_useAtlas = false; me = you = 0; bool good = true; g_lastseq.clear();
	for (int s = 0; s < N && good; s++){
		u64 ok = 0; int v = term(me, you, ok);
		if (v != 2){ good = false; break; }
		int r = g() % __builtin_popcountll(ok); while (r--) ok &= ok - 1; g_lastseq += "0123456789abcdef"[__builtin_ctzll(ok) & 15]; me |= ok & -ok; swap(me, you);
	}
	if (good){ u64 ok = 0; good = term(me, you, ok) == 2; }
	g_useAtlas = true; return good;
}
static string seqstr(const string& s){ return s; }
static int y48_main(int argc, char** argv){
	init_lines();
	for (int l = 0; l < LINES_NUM; l++) for (int c = 0; c < 64; c++) if (LINES[l] >> c & 1) CL[c][NCL[c]++] = LINES[l];
	init_sym(); AB::init(); CFL::init(); LEAF::init(); VC::init(); if (getenv("P1_DLZ")) PN::DLZ = atoi(getenv("P1_DLZ")); if (getenv("P1_ABLZ")) PN::ABLZ = atoi(getenv("P1_ABLZ")); if (getenv("P1_CFG")){ int c = atoi(getenv("P1_CFG")); if (c & 16) PN::DLZ = 1; if (c & 32) PN::ABLZ = 1; if (c & 64) VC::la = 1; } if (getenv("P1_ABVCF") && atoi(getenv("P1_ABVCF")) && VC::on){ AB::vcfHook = VC::win; if (getenv("P1_ABVCFMAX")) AB::vcfMax = atoi(getenv("P1_ABVCFMAX")); } VT::init(); if (getenv("ZS_LEAFAB")) PN::LEAFAB = atoi(getenv("ZS_LEAFAB")); if (getenv("ZS_ABBUD")) PN::ABBUD = strtoull(getenv("ZS_ABBUD"), 0, 10); g_refAtlas = getenv("ZS_REFATLAS") != nullptr; if (getenv("ZS_NOSTORELEAF")) PN::STORELEAF = false; if (getenv("ZS_INIT")) PN::INITMODE = atoi(getenv("ZS_INIT")); if (getenv("ZS_TLIM")) g_tlim = atof(getenv("ZS_TLIM")); PN::init(getenv("ZS_TTBITS") ? atoi(getenv("ZS_TTBITS")) : 23);
	const char* ap = getenv("ZS_ATLAS");
	string atlasPath = ap ? ap : "../../../../weights/endgame/atlas_canonical_compact_e8.bin";
	if (!getenv("ZS_NOATLAS")){ try { ATLAS = new earlier::CompactAtlas(atlasPath.c_str()); } catch (exception& e){ fprintf(stderr, "atlas load failed: %s (continuing without)\n", e.what()); ATLAS = nullptr; } }
	fprintf(stderr, "atlas: %s\n", ATLAS ? "on" : "off");
	string cmd = argc > 1 ? argv[1] : "";
	if (cmd == "ab" || cmd == "pn"){
		u64 me, you; if (!parse(argv[2], me, you)){ puts("bad seq"); return 1; }
		u64 lim = argc > 3 ? strtoull(argv[3], 0, 10) : 4000000000ull;
		Res r = cmd == "ab" ? solve_ab(me, you, lim) : solve_pn(me, you, lim);
		printf("%s stones=%d value(black)=%s nodes=%llu time=%.2fs\n", cmd.c_str(), __builtin_popcountll(me | you), r.ok ? (r.v > 0 ? "+1" : r.v < 0 ? "-1" : "0") : "?", r.nodes, r.t);
		return 0;
	}
	if (cmd == "p1"){ // 単一の問い: att=0 黒勝ちか, 1 白勝ちか
		u64 me, you; parse(argv[2], me, you); int att = atoi(argv[3]); PN::clear(); PN::nodes = PN::evals = PN::abnodes = 0;
		auto t0 = chrono::steady_clock::now(); PN::timeout = false; PN::deadline = t0 + chrono::milliseconds((long long)(g_tlim * 1000)); int r = PN::prove(me, you, att, 4000000000ull);
		printf("p1 stones=%d CF=%d from=%d lvl=%d certCalls=%llu certHits=%llu cacheHits=%llu certTime=%.2fs | ", __builtin_popcountll(me | you), CFL::on, CFL::from, CFL::lvl, CFL::calls, CFL::hits, CFL::cacheHits, CFL::secs);
		printf("dnecCut=%llu ", LEAF::dnecCut); printf("D=%d dCalls=%llu dHits=%llu dpreHits=%llu dTime=%.2fs necCut=%llu lazy=%d | ", LEAF::Don, LEAF::dcalls, LEAF::dhits, LEAF::dpreHits, LEAF::dsecs, LEAF::necCut, LEAF::lazy);
		printf("vct=%d L=%d K=%lld bud=%lld calls=%llu hits=%llu vtnodes=%llu ", VT::on, VT::L, VT::K, VT::BUD, VT::calls, VT::hits, VT::nodesTot);
		printf("nm=%d nmv=%d nmHit=%llu ", VC::nm, VC::nmv, VC::nmHit);
		printf("abvcf=%d max=%d abvCalls=%llu abvHits=%llu ", AB::vcfHook ? 1 : 0, AB::vcfMax, AB::vcfCalls, AB::vcfHits);
		printf("dlz=%d ablz=%d ", PN::DLZ, PN::ABLZ);
		printf("abCalls=%llu abSolved=%llu abnodes=%llu abSecs=%.2f ", PN::abCalls, PN::abSolved, PN::abnodes, PN::abSecs);
		printf("la=%d laEv=%llu laHit=%llu la2Hit=%llu ", VC::la, VC::laEv, VC::laHit, VC::la2Hit);
		printf("vcf=%d bud=%lld calls=%llu hits=%llu aborts=%llu vnodes=%llu vsec=%.2f | ", VC::on, VC::BUD, VC::calls, VC::hits, VC::aborts, VC::nodesTot, VC::secs);
		printf("p1 att=%d result=%d mid=%llu evals=%llu time=%.2fs\n", att, r, PN::nodes, PN::evals, chrono::duration<double>(chrono::steady_clock::now() - t0).count()); return 0; }
	if (cmd == "cmp" || cmd == "cmpf"){
		vector<pair<u64,u64>> P; vector<string> PS; int N = 0; u64 lim;
		if (cmd == "cmp"){ N = atoi(argv[2]); int cnt = atoi(argv[3]); mt19937 g(atoi(argv[4])); lim = strtoull(argv[5], 0, 10);
			while ((int)P.size() < cnt){ u64 me, you; if (randpos(g, N, me, you)){ P.push_back({me, you}); PS.push_back(g_lastseq); } } }
		else { FILE* fp = fopen(argv[2], "r"); char buf[256]; lim = strtoull(argv[3], 0, 10);
			while (fp && fscanf(fp, "%255s", buf) == 1){ u64 me, you; if (parse(buf, me, you)){ u64 ok; if (term(me, you, ok) == 2){ P.push_back({me, you}); PS.push_back(buf); } } } if (fp) fclose(fp); }
		bool noab = argc > 6 && string(argv[6]) == "noab";
		int mism = 0, bothok = 0, abok = 0, pnok = 0, cntv[3] = {0,0,0}; double tab = 0, tpn = 0; vector<double> ra;
		for (size_t pi = 0; pi < P.size(); pi++){ auto& p = P[pi];
			Res b = noab ? Res{0,0,0,false} : solve_ab(p.first, p.second, lim);
			Res d = solve_pn(p.first, p.second, lim);
			int st = __builtin_popcountll(p.first | p.second);
			if (b.ok) abok++; if (d.ok) pnok++; if (d.ok) cntv[d.v + 1]++;
			if (b.ok && d.ok){ bothok++; if (b.v != d.v) mism++; tab += b.t; tpn += d.t; ra.push_back((b.t + 1e-4) / (d.t + 1e-4)); }
			printf("%s st=%d ab=%s(%llu,%.2fs) pn=%s(%llu,%.2fs)\n", PS[pi].c_str(), st, b.ok ? to_string(b.v).c_str() : "?", b.nodes, b.t, d.ok ? to_string(d.v).c_str() : "?", d.nodes, d.t);
			fflush(stdout);
		}
		sort(ra.begin(), ra.end());
		printf("SUMMARY n=%d abSolved=%d pnSolved=%d both=%d mismatch=%d | pn values B/D/W=%d/%d/%d | time(both) ab=%.1fs pn=%.1fs ratio_total=%.2f ratio_median=%.2f atlasHits=%llu\n",
			(int)P.size(), abok, pnok, bothok, mism, cntv[2], cntv[1], cntv[0], tab, tpn, tab / (tpn + 1e-9), ra.empty() ? 0 : ra[ra.size() / 2], atlasHits);
		return 0;
	}
	if (cmd == "line"){
		string s = argv[2]; int from = atoi(argv[3]), to = atoi(argv[4]), step = atoi(argv[5]); u64 lim = strtoull(argv[6], 0, 10);
		g_guess = argc > 7 ? atoi(argv[7]) : 0;
		for (int k = to; k >= from; k -= step){ if (k > (int)s.size()) continue;
			u64 me, you; parse(s.substr(0, k), me, you); u64 ok; int tv = lastDone(you) ? -1 : term(me, you, ok); // Z5 修正
			Res r = solve_pn(me, you, lim); if (r.ok && r.v != 0) g_guess = r.v;
			printf("[CF=%d certCalls=%llu hits=%llu certTime=%.2fs] ", CFL::on, CFL::calls, CFL::hits, CFL::secs);
		printf("k=%d mover=%s value(black)=%s nodes=%llu time=%.2fs%s\n", k, (k & 1) ? "W" : "B", r.ok ? (r.v > 0 ? "+1" : r.v < 0 ? "-1" : "0") : "?", r.nodes, r.t, tv != 2 ? " (terminal)" : ""); fflush(stdout);
		}
		return 0;
	}
	if (cmd == "alt"){
		string s = argv[2]; int k = atoi(argv[3]); u64 lim = strtoull(argv[4], 0, 10); g_guess = argc > 5 ? atoi(argv[5]) : 0;
		string pre = s.substr(0, k); u64 me, you; parse(pre, me, you);
		u64 occ = me | you;
		for (int c = 0; c < 16; c++){
			if ((occ >> (48 + c)) & 1) continue;
			string t = pre + "0123456789abcdef"[c]; u64 m2, y2; parse(t, m2, y2);
			u64 ok; int tv = lastDone(y2) ? -1 : term(m2, y2, ok); Res r; // Z5 修正
			if (tv != 2){ int st = k + 1; int v = (st & 1) ? -tv : tv; r = {v, 0, 0, true}; } // tv は子の手番側視点
			else r = solve_pn(m2, y2, lim);
			printf("k=%d move=%c%s value(black)=%s nodes=%llu time=%.2fs%s\n", k, "0123456789abcdef"[c], (k < (int)s.size() && s[k] == "0123456789abcdef"[c]) ? "*" : " ",
				r.ok ? (r.v > 0 ? "+1" : r.v < 0 ? "-1" : "0") : "?", r.nodes, r.t, tv != 2 ? " (terminal)" : ""); fflush(stdout);
		}
		return 0;
	}
	if (cmd == "vctchk"){ // vctchk <stones> <count> <seed> <abLimit> <depth> <budget>: VT::win が true の局面は αβ で手番側の勝ちでなければならない
		int N = atoi(argv[2]), cnt = atoi(argv[3]); mt19937 g(atoi(argv[4])); u64 lim = strtoull(argv[5], 0, 10); int dd = atoi(argv[6]); long long bb = atoll(argv[7]);
		if (!VT::on){ puts("set P1_VCF=3 P1_VCT=3"); return 1; }
		int n = 0, hit = 0, bad = 0, unk = 0, abwin = 0, abok = 0, vcf = 0;
		while (n < cnt){ u64 me, you; if (!randpos(g, N, me, you)) continue; n++; bool v0 = VC::win(me, you); bool v = VT::win(me, you, dd, bb); if (v0) vcf++;
			Res b = solve_ab(me, you, lim); int st = __builtin_popcountll(me | you); int mvv = (st & 1) ? -b.v : b.v;
			if (b.ok){ abok++; if (mvv == 1) abwin++; }
			if (v){ hit++; if (!b.ok) unk++; else if (mvv != 1){ bad++; printf("BAD %s ab(mover)=%d\n", g_lastseq.c_str(), mvv); } } }
		printf("vctchk stones=%d depth=%d n=%d abSolved=%d abMoverWin=%d vcfHit=%d vctHit=%d vctHitUnverified=%d BAD=%d\n", N, dd, n, abok, abwin, vcf, hit, unk, bad); return 0;
	}
	if (cmd == "vcfchk"){ // vcfchk <stones> <count> <seed> <abLimit>: VC::win が true の局面は αβ で手番側の勝ちでなければならない
		int N = atoi(argv[2]), cnt = atoi(argv[3]); mt19937 g(atoi(argv[4])); u64 lim = strtoull(argv[5], 0, 10);
		if (!VC::on){ puts("set P1_VCF=3"); return 1; }
		int n = 0, hit = 0, bad = 0, unk = 0, abwin = 0, abok = 0;
		while (n < cnt){ u64 me, you; if (!randpos(g, N, me, you)) continue; n++; bool v = VC::win(me, you);
			Res b = solve_ab(me, you, lim); int st = __builtin_popcountll(me | you); int mvv = (st & 1) ? -b.v : b.v;
			if (b.ok){ abok++; if (mvv == 1) abwin++; }
			if (v){ hit++; if (!b.ok) unk++; else if (mvv != 1){ bad++; printf("BAD %s ab(mover)=%d\n", g_lastseq.c_str(), mvv); } } }
		printf("vcfchk stones=%d n=%d abSolved=%d abMoverWin=%d vcfHit=%d vcfHitUnverified=%d BAD=%d aborts=%llu\n", N, n, abok, abwin, hit, unk, bad, VC::aborts); return 0;
	}
	if (cmd == "atlaschk"){
		if (!ATLAS) return 1; int cnt = atoi(argv[2]); mt19937 g(atoi(argv[3])); int n = 0, mm = 0, tries = 0;
		while (n < cnt && tries < 100000000){ tries++; u64 me, you; if (!randpos(g, 56, me, you)) continue;
			// 静穏のみ
			u64 occ = me | you, mv = (occ << 16 | 0xffffull) & ~occ; bool q = true;
			for (u64 t = mv; t; t &= t - 1){ int c = __builtin_ctzll(t); if (wins(me | 1ull << c, c) || wins(you | 1ull << c, c)) q = false; }
			if (!q) continue;
			int a = ATLAS->evaluate_lazy(me, you); Res b = solve_ab(me, you, 1ull << 40); int bv = b.v; // 56 石は黒番なので黒視点=手番視点
			n++; if (a != bv) mm++; }
		printf("atlaschk n=%d mismatch=%d\n", n, mm); return 0;
	}
	puts("unknown command"); return 2;
}

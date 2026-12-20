#pragma once
// code/endgame_rules.hpp
// judge の論理は Lean で証明済み(F4 あり・なしとも)。
// C++ と Lean の写しの一致は証明ではなく照合(5,665,966 局面で食い違い 0)。
// ============================================================================================
// 最終盤の確定判定(探索なし)。4×4×4 重力付き立体四目並べ。
//
//   int erfast::judge(unsigned long long black, unsigned long long white, int turn)
//       戻り値: erfast::UNKNOWN(0) / erfast::BLACK_WIN(1) / erfast::WHITE_WIN(2) / erfast::DRAW(3)
//   int erfast::judge_mover(unsigned long long me, unsigned long long you, int turn, int* value)
//       me = 手番側の石。確定したら true(非 0)を返し、*value に手番側から見た +1 / 0 / -1 を入れる。
//
// 入力
//   black, white : 黒石・白石の 64 ビット盤面。マス (x,y,z) はビット x + 4*y + 16*z(code/ の Board と同じ)。z = 0 が段 1。
//   turn         : 次に指す手の番号(= 石の数 + 1)。奇数なら黒番、偶数なら白番。
//
// 前提(呼び出し側が保証すること)
//   1. 石は重ならず、各柱は下から隙間なく積まれ、石数が turn - 1 で、黒が先手の石数(黒 = 白 または 黒 = 白 + 1)。
//   2. 盤上にどちらの四目も無い。
//   3. 制約(C): 今すぐ置けるマスにどちらのリーチも無い。
//      各定理の証明は制約(C) を使わない(定理 B3 だけは白の即置可能リーチが無いことを自分で確かめる)。
//      ただし検証(厳密解つき 4,365,966 局面)は制約(C) の局面でしか行っていない。制約(C) の成り立つ位置でだけ呼ぶこと。
//   4. 満杯(turn = 65)では呼ばない。
//
// 判定に使う規則(当てる順。先に当たったものを返す)
//   白勝ち : 系 W2*(影のマス)、系 F1(白番)、系 F2(黒番)、系 F3
//            ERF_USE_F4 が 1(既定)なら系 F4(Q の対による阻止)も使う
//   黒勝ち : 定理 B、定理 B3
//   引き分け: 系 DR =「黒は勝てない(W1* または定理 D)」かつ「白は勝てない(定理 D)」
//   定理 Q の「Q ゲームを全部調べる」判定は入れていない(小さいとはいえゲームの探索になるため)。
//
// 手番の条件: F1 は白番だけ、F2 は黒番だけ。定理 B・定理 D・F4 は手番で条件が変わる(中で turn から決める)。
// 木の探索はしない。盤面への石の仮置きもしない。定理 D の中で、初手・確保マス・対の選び方を調べる小さな組合せの探索だけを行う。
// 入出力なし。初期化不要(ライン表はコンパイル時に作る)。スレッド安全(書き込む共有状態なし)。
//
// ビルド: C++17。-march=native(AVX2)があればラインの走査に AVX2 を使う。無くても同じ結果を返す。
// マクロ: ERF_USE_F4(既定 1)= 系 F4 を使う / ERF_NO_AVX2 = AVX2 を使わない / ERF_STAGE = 計測専用(定義しないこと)。
// 確認: 素朴な版と、厳密解つき 4,365,966 局面すべてで結果が一致(F4 あり・なし、AVX2 あり・なし)。
// 時間(参考値。-O2 -march=native、無作為な順): 1 回の平均 約 290 ns。turn 53 で約 510 ns、turn 57 で約 300 ns、
//   turn 62 で約 120 ns。確定した場合 約 230 ns、未確定の場合 約 540 ns。
// ============================================================================================
#ifndef ERF_USE_F4
#define ERF_USE_F4 1
#endif
#if defined(__AVX2__)
#include <immintrin.h>
#endif
namespace erfast {
typedef unsigned long long u64;
enum { UNKNOWN = 0, BLACK_WIN = 1, WHITE_WIN = 2, DRAW = 3 };
constexpr u64 LV0 = 0x000000000000ffffULL, LV1 = 0x00000000ffff0000ULL, LV2 = 0x0000ffff00000000ULL, LV3 = 0xffff000000000000ULL;
constexpr u64 EVEN = LV1 | LV3, COL0 = 0x0001000100010001ULL;

struct LineTable { u64 line[76]; };
constexpr LineTable make_lines() {
    LineTable t{}; int n = 0;
    constexpr int D[13][3] = {{1,0,0},{0,1,0},{0,0,1},{1,1,0},{1,-1,0},{1,0,1},{1,0,-1},{0,1,1},{0,1,-1},{1,1,1},{1,1,-1},{1,-1,1},{1,-1,-1}};
    for (int d = 0; d < 13; ++d) for (int x = 0; x < 4; ++x) for (int y = 0; y < 4; ++y) for (int z = 0; z < 4; ++z) {
        const int px = x - D[d][0], py = y - D[d][1], pz = z - D[d][2];
        if (px >= 0 && px < 4 && py >= 0 && py < 4 && pz >= 0 && pz < 4) continue;
        const int ex = x + 3*D[d][0], ey = y + 3*D[d][1], ez = z + 3*D[d][2];
        if (ex < 0 || ex > 3 || ey < 0 || ey > 3 || ez < 0 || ez > 3) continue;
        u64 m = 0; for (int k = 0; k < 4; ++k) m |= 1ULL << ((x + k*D[d][0]) + 4*(y + k*D[d][1]) + 16*(z + k*D[d][2]));
        t.line[n++] = m;
    }
    return t;
}
inline constexpr LineTable LT = make_lines();

struct Ctx {
    u64 black, white, empty, hand, Q, BE;
    u64 rB, rW;            // 黒・白のリーチ(1 マスの残余集合)の和
    u64 SB[77], SW[77];    // 残余集合(相手の石を含まないラインの空き部分)。1 マスの集合は重複して入ることがある
    int nb, nw, E; bool btm;
};
static inline int pc(u64 v) { return __builtin_popcountll(v); }

// ---- 定理 D: 阻止側 X(blackBlocks なら黒)が相手に四目を作らせない戦略を持つか ----
struct DWork { u64 U[76]; u64 cand[76][10]; int ncand[76]; int n; u64 chosen[40]; int nch; };
static inline bool d_match(DWork& w, int i, u64 used) {
    for (; i < w.n; ++i) { bool hit = false; for (int k = 0; k < w.nch; ++k) if ((w.U[i] & w.chosen[k]) == w.chosen[k]) { hit = true; break; } if (!hit) break; }
    if (i == w.n) return true;
    for (int k = 0; k < w.ncand[i]; ++k) { const u64 p = w.cand[i][k]; if (p & used) continue; w.chosen[w.nch++] = p; if (d_match(w, i + 1, used | p)) return true; --w.nch; }
    return false;
}
static inline bool d_level(const Ctx& c, bool blackBlocks, bool useFatal) {
    const u64* T0 = blackBlocks ? c.SW : c.SB; const int n0 = blackBlocks ? c.nw : c.nb;
    const u64 rX = blackBlocks ? c.rB : c.rW;
    const bool blockerToMove = (blackBlocks == c.btm);
    const int oppMoves = blockerToMove ? c.E / 2 : (c.E + 1) / 2;
    const u64 R = useFatal ? (rX & LV2 & (c.empty << 16)) : 0;          // 致命柱の r(段 3 のリーチで、真下の段 2 が空)
    const u64 fgates = R >> 16, fcover = R << 16, fban = fgates | R | fcover;
    const u64 fcols = ((R >> 32) & 0xffffULL) * COL0;
    u64 T[76]; int n = 0; u64 uni = 0;
    for (int i = 0; i < n0; ++i) { const u64 t = T0[i]; if (pc(t) > oppMoves || (t & fcover)) continue; T[n++] = t; uni |= t; }
    if (!n) return true;
    // 確保マス e の候補(g = e の真下)。相手の集合に入っているものだけ意味がある
    u64 e4, e32;
    if (blackBlocks) { e4 = (c.empty & LV1) << 16; e32 = fgates ? (((c.empty & LV2) << 16) | ((c.empty & LV0) << 16)) : 0; }
    else { e4 = ((c.empty & LV2) << 16) | ((c.empty & LV0) << 16); e32 = fgates ? ((c.empty & LV1) << 16) : 0; }
    e4 &= ~fcols & uni; e32 &= ~fcols & uni;
    const u64 xs = blockerToMove ? (c.hand & uni) : 0;
    DWork w;
    for (int si = 0; si < 3; ++si) {
        u64 es = si == 0 ? 1 : si == 1 ? e4 : e32;       // si = 0 は「確保マスなし」を 1 回
        for (; es; es &= es - 1) {
            const u64 e = si == 0 ? 0 : (es & -es), g = e >> 16;
            for (u64 xi = xs, first = 1; first || xi; ) {
                u64 x = 0; if (first) first = 0; else { x = xi & -xi; xi &= xi - 1; }
                if (x && (x == g || (si == 2 && (x & fgates)))) continue;
                const u64 hit = x | e, ban = hit | g | fban;
                w.n = 0; bool feasible = true;
                for (int i = 0; i < n && feasible; ++i) {
                    const u64 t = T[i]; if (t & hit) continue;
                    const u64 a = t & ~ban, hp = a & c.hand; int k = 0;
                    for (u64 p = hp; p; p &= p - 1) for (u64 q = p & (p - 1); q; q &= q - 1) w.cand[w.n][k++] = (p & -p) | (q & -q);
                    for (u64 v = a & (a >> 16); v; v &= v - 1) { const u64 lo = v & -v; w.cand[w.n][k++] = lo | (lo << 16); }
                    if (!k) feasible = false;
                    w.ncand[w.n] = k; w.U[w.n++] = t;
                }
                if (!feasible) continue;
                if (!w.n) return true;
                w.nch = 0;
                if (d_match(w, 0, 0)) return true;
            }
            if (si == 0) break;
        }
    }
    return false;
}
static inline bool theoremD(const Ctx& c, bool blackBlocks) {
    if (d_level(c, blackBlocks, false)) return true;
    const u64 rX = blackBlocks ? c.rB : c.rW;
    if (!(rX & LV2 & (c.empty << 16))) return false;      // 致命柱が無ければ結果は同じ
    return d_level(c, blackBlocks, true);
}

// ---- 定理 B・B3----
static inline bool ruleB_tower(const Ctx& c, int col_) {
    const u64 col = COL0 << col_, empty = c.empty, hand = c.hand, rB = c.rB;
    const u64 Z = (rB >> 16) & empty;
    const u64 extra = ((rB & LV1 & (empty << 16)) << 16) & empty & ~col;
    const u64 N = (empty & EVEN & ~hand & ~col) | (col & (LV2 | LV3)) | extra;
    u64 V[76]; int nv = 0;
    for (int i = 0; i < c.nw; ++i) { const u64 t = c.SW[i]; if (t & N) continue; if (pc(t & Z) >= 2) continue; V[nv++] = t; }
    if (!nv) return true;
    const u64 Qc = (hand & EVEN & ~col) | (hand & col & LV0);
    auto ok = [&](u64 s0) { u64 used = 0; for (int i = 0; i < nv; ++i) { if (V[i] & s0) continue; const u64 q = V[i] & Qc; if (pc(q) < 2 || (q & used)) return false; used |= q; } return true; };
    if (!c.btm) return ok(0);
    for (u64 t = Qc; t; t &= t - 1) if (ok(t & -t)) return true;
    return false;
}
static inline bool white_can_force(const Ctx& c, int col_) {
    if ((c.rW >> 16) & c.hand) return true;
    const u64 c2 = 1ULL << (col_ + 16), hand = c.hand;
    for (int i = 0; i < c.nw; ++i) { const u64 e = c.SW[i]; if (pc(e) != 2) continue; const u64 a = e & -e, b = e ^ a;
        if ((a & hand) && ((b & hand) || b == (a << 16))) return true;
        if ((b & hand) && ((a & hand) || a == (b << 16))) return true;
        if ((e & c2) && ((e ^ c2) & hand)) return true; }
    return false;
}
static inline bool black_rule(const Ctx& c) {
    for (u64 tw = (c.rB >> 32) & (c.empty >> 16) & 0xffffULL; tw; tw &= tw - 1) if (ruleB_tower(c, __builtin_ctzll(tw))) return true;
    if (c.rW & c.hand) return false;
    for (u64 cc = c.hand & (c.rB >> 16) & (c.rB >> 32) & ~(c.rW >> 16) & 0xffffULL; cc; cc &= cc - 1) {
        if (c.btm) return true;
        if (!white_can_force(c, __builtin_ctzll(cc))) return true;
    }
    return false;
}

// ---- 本体 ----
static inline int judge(u64 black, u64 white, int turn) {
    Ctx c; c.black = black; c.white = white; c.empty = ~(black | white);
    c.hand = (((black | white) << 16) | 0xffffULL) & c.empty;
    c.Q = c.hand & EVEN; c.BE = c.empty & EVEN & ~c.hand;
    c.E = 65 - turn; c.btm = (turn & 1) != 0;
    c.nb = c.nw = 0; c.rB = c.rW = 0;
    // 76 ラインを分岐なしで走査する。同じ 1 マスのリーチが複数のラインから出ても、そのまま重複して入れる
    // (どの規則の結論も重複で変わらない。素朴な版は重複を除くが、判定結果は同じ)。
    c.SB[0] = c.SW[0] = 0;
#if defined(__AVX2__) && !defined(ERF_NO_AVX2)
    {
        const __m256i vb = _mm256_set1_epi64x((long long)black), vw = _mm256_set1_epi64x((long long)white), z = _mm256_setzero_si256();
        for (int i = 0; i < 76; i += 4) {
            const __m256i l4 = _mm256_loadu_si256((const __m256i*)(LT.line + i));
            const int nbk = _mm256_movemask_pd(_mm256_castsi256_pd(_mm256_cmpeq_epi64(_mm256_and_si256(l4, vb), z)));
            const int nwh = _mm256_movemask_pd(_mm256_castsi256_pd(_mm256_cmpeq_epi64(_mm256_and_si256(l4, vw), z)));
            for (int m = nbk | nwh; m; m &= m - 1) {
                const int j = __builtin_ctz(m); const u64 e = LT.line[i + j] & c.empty;
                const u64 isB = (u64)(nwh >> j & 1), isW = (u64)(nbk >> j & 1), ne = (u64)(e != 0);
                const u64 sm = (e & (e - 1)) ? 0 : e;
                c.SB[c.nb] = e; c.nb += int(isB & ne); c.SW[c.nw] = e; c.nw += int(isW & ne);
                c.rB |= sm & (0 - isB); c.rW |= sm & (0 - isW);
            }
        }
    }
#else
    for (int i = 0; i < 76; ++i) {
        const u64 l = LT.line[i], e = l & c.empty;
        const u64 isB = (u64)((l & white) == 0), isW = (u64)((l & black) == 0), ne = (u64)(e != 0);
        const u64 sm = (e & (e - 1)) ? 0 : e;
        c.SB[c.nb] = e; c.nb += int(isB & ne); c.SW[c.nw] = e; c.nw += int(isW & ne);
        c.rB |= sm & (0 - isB); c.rW |= sm & (0 - isW);
    }
#endif
#if defined(ERF_STAGE) && ERF_STAGE == 1                 // 計測専用: 76 ラインの走査だけで戻る
    return int((c.nb + c.nw + pc(c.rB ^ c.rW) + pc(c.SB[0] ^ c.SW[0])) & 3);
#endif
    // --- 白勝ち(定理 W・Q の系)---
    const u64 shadow = ((c.rW & c.BE) << 16) & c.empty, block = c.BE | shadow;
    int nEff = 0; u64 qAnd = ~0ULL;                       // 止まらない黒の集合の個数と、その全部に入っている Q のマス
#if ERF_USE_F4
    u64 eff[76];
#endif
    for (int i = 0; i < c.nb; ++i) { const u64 s = c.SB[i]; if (s & block) continue; qAnd &= s;
#if ERF_USE_F4
        eff[nEff] = s;
#endif
        ++nEff; }
    bool hasWBE = false; u64 wq1 = 0;                     // 白に BE だけの集合があるか / 「BE + Q のマス 1 個」の集合の Q のマス
    for (int i = 0; i < c.nw; ++i) { const u64 r = c.SW[i] & ~c.BE; if (!r) hasWBE = true; else if (!(r & (r - 1)) && (r & c.Q)) wq1 |= r; }
    if (nEff == 0) {
        if (hasWBE) return WHITE_WIN;                                      // W2*
        if (c.btm) { if (pc(wq1) >= 2) return WHITE_WIN; }                  // F2
        else if (wq1) return WHITE_WIN;                                    // F1(止まらない集合なし)
        if (pc(c.Q & (c.rW >> 16)) >= 2) return WHITE_WIN;                  // F3
    } else if (!c.btm) {
        const u64 qc = qAnd & c.Q;                                         // F1
        if (qc && (hasWBE || (qc & wq1))) return WHITE_WIN;
    }
#if ERF_USE_F4
    bool f4block = false;
    if (nEff) {
        auto pairBlock = [&](u64 q0) { u64 used = 0; for (int i = 0; i < nEff; ++i) { if (eff[i] & q0) continue; const u64 q = eff[i] & c.Q; if (pc(q) < 2 || (q & used)) return false; used |= q; } return true; };
        if (c.btm) { if (pairBlock(0)) { f4block = true; if (hasWBE) return WHITE_WIN; } }
        else { for (u64 qq = c.Q; qq; qq &= qq - 1) { const u64 q0 = qq & -qq; if (!pairBlock(q0)) continue; f4block = true; if (hasWBE || (wq1 & q0)) return WHITE_WIN; } }
    }
#endif
#if defined(ERF_STAGE) && ERF_STAGE == 2                 // 計測専用: 白勝ちの規則までで戻る
    return UNKNOWN;
#endif
    // --- 黒勝ち(定理 B・B3)---
    if (black_rule(c)) return BLACK_WIN;
#if defined(ERF_STAGE) && ERF_STAGE == 3                 // 計測専用: 黒勝ちの規則までで戻る
    return UNKNOWN;
#endif
    // --- 引き分け(系 DR)---
    bool bcw = nEff == 0;
#if ERF_USE_F4
    bcw = bcw || f4block;
#endif
    if (!theoremD(c, true)) return UNKNOWN;               // 白は勝てない、が言えない
    if (!bcw && !theoremD(c, false)) return UNKNOWN;      // 黒は勝てない、が言えない
    return DRAW;
}
static inline int judge_mover(u64 me, u64 you, int turn, int* value) {
    const bool btm = (turn & 1) != 0;
    const int v = btm ? judge(me, you, turn) : judge(you, me, turn);
    if (v == UNKNOWN) return 0;
    *value = v == DRAW ? 0 : ((v == BLACK_WIN) == btm ? 1 : -1);
    return 1;
}
} // namespace erfast

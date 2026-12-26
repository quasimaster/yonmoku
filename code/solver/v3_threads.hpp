#pragma once
// =============================================================================
//  v3_threads.hpp : 読み切りの探索器「合成 v3」の写し(スレッドごとに状態を持つ版)
//
//  make_v3_threads.py が作ったファイル。手で直さない。使い方は solver.hpp。変えた所は make_v3_threads.py の先頭。
//  元(この順でまとめた):
//    endgame_rules.hpp  c9223c45788c339fed4a14b914e9aab1fb3df4de224d2f600c5948a38b54a795
//    er1.hpp  8ed1751e09fc77377167a083e13952868fb544f74b4fcce8c68b5fda5f17e8c5
//    atlas_compact_copy.hpp  73a326cb48ac83157739f664566363b3e592ddf1b77dc588ced9a193fe9d9d1f
//    cf3.hpp  56e431dc66d5f0c6964681308f7c4b8d48ad812c6258482e372472754772becb
//    dcf.hpp  a6ce85c344eeae2978c79c507b6034888f0b0f6d4583bd33e27eccc091c72eaa
//    c_t_y48_v3.hpp  dc3604f4b5779e61983dc729a626244e7b5c88bad7be27ce173fdb45a048a418
//  AVX2 と FMA が要る(-march=native)。1 スレッドが使うメモリは、予約 約 170 MB・実際に使う分 約 25〜40 MB(設定 ttb=18 のとき)
// =============================================================================
#include "../common.hpp"
#include "../board.hpp"
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <immintrin.h>
#include <stdexcept>
#include <vector>
#include <wchar.h>

namespace solver_v3 {
// 環境変数は読まない(プロセス全体で共有しているので)。k2v2_init が決める 3 つの値だけを、ここで返す
static inline const char* getenv(const char* k) { return !strcmp(k, "ZS_D") ? "1" : !strcmp(k, "ZS_DFROM") ? "21" : !strcmp(k, "P1_VCF") ? "3" : nullptr; }
static inline int _putenv(const char*) { return 0; }
static inline void init_lines() {}                         // 勝ちラインの表は、プログラムの初めに 1 回だけ作ってあるものを使う
static thread_local unsigned long long g_limit = ~0ull;   // 1 つの問いで読んでよい局面の数(証明数の探索 + αβ)
#define K2_OVER() (nodes + abnodes > g_limit)             // 証明数の探索が 16 局面進むごとに調べる

// ################ endgame_rules.hpp ################
// code/endgame_rules.hpp
// ★研究/最終盤/B_論文2検証/fast/endgame_rules_fast.hpp の写し。違いはこの説明と、ERF_USE_F4 の既定を 1 にした点だけ(判定の処理は同じ)。
//   judge の論理は Lean で証明済み(F4 あり・なしとも。lean/Yonmoku/Endgame/JudgeSound.lean の judge_sound)。
//   C++ と Lean の写しの一致は証明ではなく照合(5,665,966 局面で食い違い 0。研究/Lean検証_第2期/成果の索引.md)。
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
//   白勝ち : 系 W2*(影のマス)、系 F1(白番)、系 F2(黒番)、系 F3        … 報告 10
//            ERF_USE_F4 を 1 にすると系 F4(Q の対による阻止)も使う          … 報告 12(実盤面でのみ確認。既定は 0)
//   黒勝ち : 定理 B、定理 B3                                               … 報告 09
//   引き分け: 系 DR =「黒は勝てない(W1* または定理 D)」かつ「白は勝てない(定理 D)」 … 報告 10
//   定理 Q の「Q ゲームを全部調べる」判定は入れていない(小さいとはいえゲームの探索になるため)。
//
// 手番の条件: F1 は白番だけ、F2 は黒番だけ。定理 B・定理 D・F4 は手番で条件が変わる(中で turn から決める)。
// 木の探索はしない。盤面への石の仮置きもしない。定理 D の中で、初手・確保マス・対の選び方を調べる小さな組合せの探索だけを行う。
// 入出力なし。初期化不要(ライン表はコンパイル時に作る)。スレッド安全(書き込む共有状態なし)。
//
// ビルド: C++17。-march=native(AVX2)があればラインの走査に AVX2 を使う。無くても同じ結果を返す。
// マクロ: ERF_USE_F4(既定 0)= 系 F4 を使う / ERF_NO_AVX2 = AVX2 を使わない / ERF_STAGE = 計測専用(定義しないこと)。
// 確認: 素朴な版(B_論文2検証/s1/naive.hpp)と、厳密解つき 4,365,966 局面すべてで結果が一致(F4 あり・なし、AVX2 あり・なし)。
// 時間(2026-11-26、i7-1260P、-O2 -march=native、無作為な順): 1 回の平均 約 290 ns。turn 53 で約 510 ns、turn 57 で約 300 ns、
//   turn 62 で約 120 ns。確定した場合 約 230 ns、未確定の場合 約 540 ns。詳細は 研究/最終盤/12_全定理の確定率と軽量実装.md。
// ============================================================================================
#ifndef ERF_USE_F4
#define ERF_USE_F4 1
#endif
#if defined(__AVX2__)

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

// ---- 定理 B・B3(報告 09。担当1 の bfinal.cpp の black_rule と同じ判定)----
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

// ################ er1.hpp ################
// 最終盤の定理を片側の問いに使う判定。研究/勝敗_コード/08_さらに速くする/prep2.py が code/endgame_rules.hpp から作った(先に endgame_rules.hpp を読むこと)。
//「攻め側(attWhite なら白、でなければ黒)が勝つか」だけを決める: 1 = 勝つ、0 = 勝てない、-1 = 分からない
namespace erfast {
static inline int judge_side(u64 black, u64 white, int turn, bool attWhite, int deep = 1) { // deep = 0: 組合せを調べる定理 D を省く、2: 確保マスだけの軽い形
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
    if (!attWhite && black_rule(c)) return 1;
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
        if (hasWBE) return attWhite ? 1 : 0;                                      // W2*
        if (c.btm) { if (pc(wq1) >= 2) return attWhite ? 1 : 0; }                  // F2
        else if (wq1) return attWhite ? 1 : 0;                                    // F1(止まらない集合なし)
        if (pc(c.Q & (c.rW >> 16)) >= 2) return attWhite ? 1 : 0;                  // F3
    } else if (!c.btm) {
        const u64 qc = qAnd & c.Q;                                         // F1
        if (qc && (hasWBE || (qc & wq1))) return attWhite ? 1 : 0;
    }
#if ERF_USE_F4
    bool f4block = false;
    if (nEff) {
        auto pairBlock = [&](u64 q0) { u64 used = 0; for (int i = 0; i < nEff; ++i) { if (eff[i] & q0) continue; const u64 q = eff[i] & c.Q; if (pc(q) < 2 || (q & used)) return false; used |= q; } return true; };
        if (c.btm) { if (pairBlock(0)) { f4block = true; if (hasWBE) return attWhite ? 1 : 0; } }
        else { for (u64 qq = c.Q; qq; qq &= qq - 1) { const u64 q0 = qq & -qq; if (!pairBlock(q0)) continue; f4block = true; if (hasWBE || (wq1 & q0)) return attWhite ? 1 : 0; } }
    }
#endif
    auto D = [&](bool x) { return deep == 1 ? theoremD(c, x) : deep == 2 ? d_level(c, x, false) : false; };
    if (attWhite) return black_rule(c) || D(true) ? 0 : -1;
    return nEff == 0 || f4block || D(false) ? 0 : -1;
}
} // namespace erfast

// ################ atlas_compact_copy.hpp ################
// 57 手目の判定表(weights/endgame/atlas_canonical_compact_e8.bin)の読み手。

// ONLINE ONLY: current-board extraction and one decision path. Contract: C.






#ifdef _WIN32

extern "C" __declspec(dllimport) int __stdcall MultiByteToWideChar(unsigned int, unsigned long, const char*, int, wchar_t*, int);
#ifndef CP_UTF8
#define CP_UTF8 65001
#endif
static inline FILE* zs_fopen_utf8(const char* path,const char* mode){ wchar_t wp[1024],wm[8]; MultiByteToWideChar(CP_UTF8,0,path,-1,wp,1024); MultiByteToWideChar(CP_UTF8,0,mode,-1,wm,8); return _wfopen(wp,wm); }
#else
static inline FILE* zs_fopen_utf8(const char* path,const char* mode){ return std::fopen(path,mode); }
#endif
namespace earlier {
using U64=uint64_t;
struct Node { uint32_t f,lo,hi; };
static_assert(sizeof(Node)==12, "atlas node layout");
struct Geo { U64 empty; uint32_t root; std::array<uint16_t,76> residual; };
struct Atlas {
    uint32_t e;
    std::array<U64,76> lines;
    std::vector<Node> nodes;
    std::vector<Geo> geometries;
    explicit Atlas(const char* path) {
        FILE* fp=zs_fopen_utf8(path,"rb");
        if(!fp) throw std::runtime_error("cannot open atlas");
        auto read=[&](void* p,size_t n) { if(std::fread(p,1,n,fp)!=n) {std::fclose(fp); throw std::runtime_error("truncated atlas");} };
        uint32_t header[4]; read(header,sizeof header);
        if(header[0]!=0x32424451 || header[1]>10 || header[2]<3 || header[2]>100000000 || header[3]>10000000) {std::fclose(fp); throw std::runtime_error("bad header");}
        e=header[1]; read(lines.data(),608);
        nodes.resize(header[2]); read(nodes.data(),nodes.size()*12);
        for(size_t i=3;i<nodes.size();++i) if(nodes[i].f>=2048 || nodes[i].lo>=i || nodes[i].hi>=i || nodes[i].lo==nodes[i].hi) {std::fclose(fp); throw std::runtime_error("bad node");}
        geometries.resize(header[3]);
        for(auto& g:geometries) {read(&g.empty,8);read(&g.root,4);read(g.residual.data(),152); if(g.root>=nodes.size()) {std::fclose(fp);throw std::runtime_error("bad root");}}
        if(std::fgetc(fp)!=EOF) {std::fclose(fp);throw std::runtime_error("trailing data");} std::fclose(fp);
        for(size_t i=0;i<geometries.size();++i) {
            const auto& g=geometries[i];
            if(__builtin_popcountll(g.empty)!=int(e) || (i && geometries[i-1].empty>=g.empty)) throw std::runtime_error("bad geometry index");
            for(auto s:g.residual) if(s >= (1u<<e)) throw std::runtime_error("bad residual");
        }
    }
    int evaluate(U64 me,U64 you,int* tests=nullptr) const {
        U64 empty=~(me|you);
        auto it=std::lower_bound(geometries.begin(),geometries.end(),empty,[](const Geo& g,U64 e){return g.empty<e;});
        if(it==geometries.end() || it->empty!=empty) throw std::runtime_error("missing geometry");
        uint32_t id=it->root; if(tests) *tests=0;
        if(id<3) return int(id)-1;
        std::array<uint8_t,2048> q{};
        for(int j=0;j<76;++j) {
            auto s=it->residual[j];
            if(!(lines[j]&you)) q[s]=1;
            if(!(lines[j]&me)) q[1024+s]=1;
        }
        while(id>=3) { const auto& n=nodes[id]; id=q[n.f]?n.hi:n.lo; if(tests) ++*tests; }
        return int(id)-1;
    }
};
}
namespace earlier {
struct CompactGeo {U64 empty,packed;uint32_t root;};
struct CompactAtlas {
    uint32_t e;std::array<U64,76> lines;std::vector<Node> nodes;std::vector<CompactGeo> geometries;
    std::array<uint8_t,4096> pair_line;
    std::array<std::array<uint8_t,8>,64> incident{};
    std::array<uint8_t,64> incident_count{};
    explicit CompactAtlas(const char* path) {
        FILE* fp=zs_fopen_utf8(path,"rb");if(!fp)throw std::runtime_error("cannot open compact atlas");
        auto read=[&](void* p,size_t n){if(std::fread(p,1,n,fp)!=n){std::fclose(fp);throw std::runtime_error("truncated compact atlas");}};
        uint32_t h[4];read(h,16);
        if(h[0]!=0x32434451||h[1]>10||h[2]<3||h[2]>100000000||h[3]>10000000){std::fclose(fp);throw std::runtime_error("bad compact header");}
        e=h[1];read(lines.data(),608);nodes.resize(h[2]);read(nodes.data(),nodes.size()*12);
        geometries.resize(h[3]);
        for(auto& g:geometries){read(&g.empty,8);read(&g.packed,8);read(&g.root,4);}
        if(std::fgetc(fp)!=EOF){std::fclose(fp);throw std::runtime_error("compact trailing data");}std::fclose(fp);
        for(size_t i=3;i<nodes.size();++i){auto n=nodes[i];if(n.f>=2048||n.lo>=i||n.hi>=i||n.lo==n.hi)throw std::runtime_error("bad compact node");}
        for(size_t i=0;i<geometries.size();++i){auto g=geometries[i];if(g.root>=nodes.size()||__builtin_popcountll(g.empty)!=int(e)||(i&&geometries[i-1].empty>=g.empty))throw std::runtime_error("bad compact geometry");
            U64 mask=0;for(unsigned j=0;j<e;++j)mask|=U64(1)<<((g.packed>>(6*j))&63);if(mask!=g.empty)throw std::runtime_error("bad packed cells");}
        pair_line.fill(255);
        for(unsigned j=0;j<76;++j)for(int a=0;a<64;++a)if(lines[j]>>a&1){
            if(incident_count[a]>=8)throw std::runtime_error("too many incident lines");incident[a][incident_count[a]++]=uint8_t(j);
            for(int b=0;b<64;++b)if(a!=b&&(lines[j]>>b&1)){auto& index=pair_line[a*64+b];if(index!=255)throw std::runtime_error("nonunique pair line");index=uint8_t(j);}
        }
    }
    int evaluate(U64 me,U64 you,int* tests=nullptr) const {
        U64 empty=~(me|you);
        auto it=std::lower_bound(geometries.begin(),geometries.end(),empty,[](const CompactGeo& g,U64 value){return g.empty<value;});
        if(it==geometries.end()||it->empty!=empty)throw std::runtime_error("missing compact geometry");
        uint32_t id=it->root;if(tests)*tests=0;if(id<3)return int(id)-1;
        std::array<uint16_t,64> index{};
        for(unsigned i=0;i<e;++i)index[(it->packed>>(6*i))&63]=uint16_t(1<<i);
        std::array<uint8_t,2048> q{};
        for(auto line:lines){bool m=!(line&you),o=!(line&me);if(!m&&!o)continue;
            U64 rest=line&empty;unsigned s=0;while(rest){s|=index[__builtin_ctzll(rest)];rest&=rest-1;}
            if(m)q[s]=1;if(o)q[1024+s]=1;
        }
        while(id>=3){auto n=nodes[id];id=q[n.f]?n.hi:n.lo;if(tests)++*tests;}return int(id)-1;
    }
    // Only answer the actual decision questions. No future-board operations.
    int evaluate_lazy(U64 me,U64 you,int* tests=nullptr) const {
        U64 empty=~(me|you);
        auto it=std::lower_bound(geometries.begin(),geometries.end(),empty,[](const CompactGeo& g,U64 value){return g.empty<value;});
        if(it==geometries.end()||it->empty!=empty)throw std::runtime_error("missing compact geometry");
        if(tests)*tests=0; return eval_at(*it,me,you);
    }
    int eval_at(const CompactGeo& g,U64 me,U64 you) const {
        const CompactGeo* it=&g; int* tests=nullptr; uint32_t id=it->root;
        while(id>=3){auto n=nodes[id];unsigned s=n.f%1024;bool other=n.f>=1024,yes=false;
            int first=__builtin_ctz(s),cell=int(it->packed>>(6*first)&63);s&=s-1;
            if(s){int second=int(it->packed>>(6*__builtin_ctz(s))&63);auto line=pair_line[cell*64+second];
                if(line==255)throw std::runtime_error("invalid pair feature");yes=!(lines[line]&(other?me:you));
            }else{U64 own=other?you:me,bit=U64(1)<<cell;
                for(int j=0;j<incident_count[cell];++j)if((lines[incident[cell][j]]&~own)==bit){yes=true;break;}
            }
            id=yes?n.hi:n.lo;if(tests)++*tests;
        }return int(id)-1;
    }
};
}

// ################ cf3.hpp ################
// cf3.hpp : 証明書 C(F) の高速版(+ aftereven)。IDX = x + 4y + 16z。自己完結(board.hpp 不使用)。
// 初めの版と同じ F の候補順・同じ R ゲームの意味(AE=0 のとき)。変更点:
//   (1) 筋をその証明書で生きているものだけに絞った配列で、脅威マスを一括計算(76 本 × 着手ループをやめる)
//   (2) R ゲームの置換表を局面間で共有(キー = 黒石・白石・F・AE。値は (B,W,F,AE) だけで決まる)
//   (3) 無関係な柱の同一視(生きた筋・群に関係する空きマスが 1 つも無い R の柱は、どれに打っても同値 → 1 本だけ試す)
//   (4) 強制手(相手の置ける勝ちマス 1 個)、自殺手(真上が相手の勝ちマス)の除外
//   (5) AE=1: aftereven。白の群 G(黒石・FB を含まず、空きは FW か R、FW を 1 個以上含む)の R 部分が全部白石になったら、
//       G の FW の各柱で G のマスより上に黒の筋 L のマスがあるとき、L を黒にとって死んだ筋とみなす
//   (6) PRUNE=1: 外す候補の柱を「その柱の空きマスを通る生きた黒筋または白石入りの筋がある柱」に絞る(健全性には無関係)




namespace CF {
typedef unsigned long long u64;
static thread_local u64 LN[76]; static thread_local int NL = 0;
static thread_local u64 CLc[64][7]; static thread_local int NCLc[64];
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
static thread_local TE* tt = nullptr; static thread_local u64 ttmask = 0;
static void ttInit(int bits){ free(tt); tt = (TE*)calloc(1ull << bits, sizeof(TE)); ttmask = (1ull << bits) - 1; }
static inline u64 hh(u64 b, u64 w, uint32_t k){ u64 x = b * 0x9E3779B97F4A7C15ull ^ (w + 0x632BE59BD9B4E019ull) * 0xC2B2AE3D27D4EB4Full ^ (u64)(k + 1) * 0xD6E8FEB86659FD93ull; x ^= x >> 31; x *= 0x94D049BB133111EBull; x ^= x >> 29; return x; }
static thread_local int SHARE = 1; static thread_local uint32_t gen = 1; // SHARE=0 なら呼び出しごとに世代を変える(局面間共有なし)
static inline int ttget(u64 b, u64 w, uint32_t k){ TE& e = tt[hh(b, w, k) & ttmask]; return (e.v && e.b == b && e.w == w && e.k == k) ? ((e.v >> 1) == (int)(gen & 0x3fffffff) || SHARE ? (e.v & 1) : -1) : -1; }
static inline void ttput(u64 b, u64 w, uint32_t k, int v){ TE& e = tt[hh(b, w, k) & ttmask]; e.b = b; e.w = w; e.k = k; e.v = (int)((gen & 0x3fffffff) << 1) | v; }

// ---- 1 回の証明書の文脈 ----
static thread_local int AE = 1, IRR = 1, PRUNE = 0, LVL = 2, VCFPRE = 1, VCFD = 8;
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
static thread_local u64 RM, FB, FW; static thread_local uint32_t KEY;
static thread_local int nb, nw, ng; static thread_local u64 bl[76], blN[76], wl[76], gR[76]; static thread_local int brs[77]; static thread_local u64 refpool[76 * 76];
static thread_local long long nodes, lim, totalNodes, deadStatic = 0, withRef = 0; static thread_local bool ab;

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
static thread_local int ORDER = 1, WTT = 0;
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
static thread_local long long withCalls = 0, BUDGET = 0, remain = 0; // BUDGET>0: 1 回の cert 全体の R ノード上限(候補全部の合計)
static bool certWith(u64 B, u64 W, int F, long long limit){
	withCalls++;
	if (BUDGET && remain <= 0) return false;
	if (!setup(B, W, F)) return false;
	nodes = 0; lim = BUDGET && remain < limit ? remain : limit; ab = false; if (!SHARE) gen++;
	bool bw = rgB(B, W); totalNodes += nodes; remain -= nodes;
	return !bw && !ab;
}
static thread_local long long calls = 0, hitPlus = 0, hitF = 0;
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

// ################ dcf.hpp ################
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


namespace DC {
typedef unsigned long long u64;
using CF::LN; using CF::NL; using CF::CLc; using CF::NCLc; using CF::colm; using CF::mvs; using CF::hgt; using CF::EVENZ; using CF::ODDZ;
// ---- 置換表(局面間共有。キー = 黒石・白石・F・MODE。値はこの 4 つだけで決まる)----
struct TE { u64 b, w; uint32_t k; int32_t v; };
static thread_local TE* tt = nullptr; static thread_local u64 ttmask = 0;
static void ttInit(int bits){ free(tt); tt = (TE*)calloc(1ull << bits, sizeof(TE)); ttmask = (1ull << bits) - 1; }
static inline u64 hh(u64 b, u64 w, uint32_t k){ u64 x = b * 0x9E3779B97F4A7C15ull ^ (w + 0x632BE59BD9B4E019ull) * 0xC2B2AE3D27D4EB4Full ^ (u64)(k + 7) * 0xD6E8FEB86659FD93ull; x ^= x >> 31; x *= 0x94D049BB133111EBull; x ^= x >> 29; return x; }
static inline int ttget(u64 b, u64 w, uint32_t k){ TE& e = tt[hh(b, w, k) & ttmask]; return (e.v && e.b == b && e.w == w && e.k == k) ? (e.v & 1) : -1; }
static inline void ttput(u64 b, u64 w, uint32_t k, int v){ TE& e = tt[hh(b, w, k) & ttmask]; e.b = b; e.w = w; e.k = k; e.v = 2 | v; }

static thread_local int MODE = 0, IRR = 1, LVL = 2;
static thread_local u64 RM, FBc, FWc; static thread_local uint32_t KEY;
static thread_local int nb, nw, np; static thread_local u64 bl[76], wl[76], wlN[76], pl[76]; // 黒の生きた筋 / 白の生きた筋とその R 部分 / 黒石を含まない筋(NL 用)
static thread_local long long nodes, lim, totalNodes = 0; static thread_local bool ab;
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
static thread_local long long calls = 0, hits = 0, withCalls = 0;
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

// ################ c_t_y48_v3.hpp ################
// ===== 合成 v3(第 23 波、K2。12-25 に固定。以後変えない。固定した時刻と照合の結果は README_合成v3.md)=====
// 合成 v2(c_t_y48_v2.hpp)に、次のものを足した。答えは変わらない(説明: README_合成v3.md、証明: 証明_速い版の正しさ.md)。使い方は v2 と同じ(k2v2_init。k2v3_init でもよい)
//   ・K4 の第 15 版の判定(K4_探索節点の定理/固定版/c_t_y48_v2k4_固定.hpp を土台にした)。設定 p2=1, vl=1, ab=3 が既定
//   ・K1 の区域の応じ方 τ′(K1_片側のF/報告_正しさ.md §16.6、mk_tau.py の 12-25 02:57 の版)。設定 rt=1 が既定。rt=0 でもとの応じ方 τ に戻る
//   ・K6 の速い節点 midG(K6_証明数の理論/ed_v3.py・m_k6_fast.hpp の 12-25 02:41 の版)。設定 g=1, nc=1, ru=1, lz=0, tie=1 が既定。g=0,nc=0 で v2 と同じ節点 midF に戻る
//   ・K2 の αβ のまとめ計算(手の点数・並べ替え・K5 の並べ方の点。値も木も前と同じ)。コンパイル時に -DK2_ABOLD でもとの式に戻る
// もとの説明(v2 のとき)は次の行から:
// ===== 合成 v2(第 23 波、K2。12-25 01:48 に固定。12-25 01:58 に、学習の値が NaN になっても「確定」に化けない守りを 1 行足した(clampv。探索の木は同じ)。以後変えない)=====
// 本番の葉の探索器 c_t_y48.hpp(12-23 09:27 の版)を、答えを変えずに速くしたもの。このファイル 1 つに、K1 の判定(第 12 版)・理由つきの表の αβ(主 + K5 の並べ方)・K6 の学習つき初期値・K2 の下請けと df-pn を全部入れてある。
// ほかに要るファイルは本番と同じ 4 つ(中身は変えていない): er1.hpp・dcf.hpp・cf3.hpp・atlas_compact_copy.hpp と、../../../../code/ の common.hpp・board.hpp・endgame_rules.hpp。コンパイルは本番と同じ(-std=c++17 -O3 -march=native)。
// 使い方(合成 v1 と同じ形):
//   1. 始めに 1 回: k2v2_init(22);             置換表 2^22 件(128 MB)。設定を変えるなら k2v2_init(22, "leafab=38")。56 石の表は、本番と同じように ATLAS = new earlier::CompactAtlas(パス) を入れる(入れなければ使わない)
//   2. 1 局面: PN::nodes = 0; PN::timeout = false; PN::deadline = 時刻; r = PN::prove(me, you, att, ~0ull >> 1);   r = 1 攻め側(att 0 = 黒、1 = 白)の勝ち、0 = 勝てない、-1 = 打ち切り
//   3. 表を空にする: PN::clear(); k2_clear();   (前の葉の結果を持ち越さないとき。ふだんは要らない)
//   設定は途中でも k2_cfg("項目=値,...") で変えられる。項目は k2_cfg と PN::cfg2・OL6::cfg の中にある
//   時計の差し替え: 読み込む前に #define K2_OVER() (打ち切るなら真になる式) を書く。書かなければ本番と同じ(実時間が PN::deadline を過ぎたら打ち切り)。df-pn の 16 節点ごとに 1 回調べる
//   本番の c_t_leaf.cpp に入れるときは、#include "c_t_y48.hpp" をこのファイルに替え、init の並び(init_lines〜PN::init)を k2v2_init に替える(環境変数の設定はそのまま)。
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




 // 最終盤の定理(erfast::judge_mover。論理は Lean で証明済み)




typedef unsigned long long u64; typedef uint32_t u32;
static thread_local u64 CL[64][7]; static thread_local int NCL[64];
static inline bool wins(u64 b, int c){ for (int i = 0; i < NCL[c]; i++) if ((b & CL[c][i]) == CL[c][i]) return true; return false; }
static inline int score(u64 me, u64 you, int c){
	int s = 0; for (int i = 0; i < NCL[c]; i++){ u64 m = CL[c][i];
		if (!(you & m)) s += 1 << (2 * __builtin_popcountll(me & m));
		if (!(me & m)) s += (1 << (2 * __builtin_popcountll(you & m))) - 1; }
	return s; }
// ======== ここから m_k2_fast.hpp ========
// 葉の探索器の下請け(ビット並列)。第 23 波 K2。どの関数も「もとの関数と同じ値」か「もとの関数が必ず -1(分からない)を返すことの十分条件」。
// 前提: c_t_y48.hpp の CL・NCL(マスごとの筋)と、endgame_rules.hpp の erfast が先に読まれていること。AVX2 が要る。

namespace K2 {
typedef unsigned long long u64;
constexpr u64 LV0 = 0xffffull, LV1 = LV0 << 16, LV2 = LV0 << 32, LV3 = LV0 << 48, EVEN = LV1 | LV3;
alignas(64) static thread_local u64 CL8[64][8];                  // マス c を通る筋。7 本に満たないところは全ビット 1(どの判定でも「死んだ筋」になる)
static void init(){ for (int c = 0; c < 64; c++) for (int i = 0; i < 8; i++) CL8[c][i] = i < NCL[c] ? CL[c][i] : ~0ull; }
// 縦以外の 12 方向: 筋は「始点 + k × 間隔」(k = 0..3)。始点の集合 SM
alignas(32) static const u64 D1[3][4] = {{1, 4, 5, 3}, {17, 15, 20, 12}, {21, 19, 13, 11}};
alignas(32) static const u64 SM[3][4] = {{0x1111111111111111ull, 0x000f000f000f000full, 0x0001000100010001ull, 0x0008000800080008ull}, {0x1111ull, 0x8888ull, 0xfull, 0xf000ull}, {0x1ull, 0x8ull, 0x1000ull, 0x8000ull}};
static inline __m256i ld(const u64* p){ return _mm256_load_si256((const __m256i*)p); }
static inline u64 hor(__m256i r){ __m128i h = _mm_or_si128(_mm256_castsi256_si128(r), _mm256_extracti128_si256(r, 1)); return (u64)_mm_cvtsi128_si64(h) | (u64)_mm_extract_epi64(h, 1); }
// 石 b(c を含む)と相手 o について、c を通る筋のうち「b が 3 個、残り 1 マスが空き」のものの、残り 1 マスの集合(VC::wcAdd と同じ)
static inline u64 reachAdd(u64 b, u64 o, int c){
	const __m256i vb = _mm256_set1_epi64x((long long)b), vo = _mm256_set1_epi64x((long long)o), m1 = _mm256_set1_epi64x(-1), z = _mm256_setzero_si256();
	const __m256i q0 = _mm256_andnot_si256(vb, ld(CL8[c])), q1 = _mm256_andnot_si256(vb, ld(CL8[c] + 4));
	const __m256i t0 = _mm256_and_si256(q0, _mm256_or_si256(vo, _mm256_add_epi64(q0, m1))), t1 = _mm256_and_si256(q1, _mm256_or_si256(vo, _mm256_add_epi64(q1, m1)));
	return hor(_mm256_or_si256(_mm256_and_si256(q0, _mm256_cmpeq_epi64(t0, z)), _mm256_and_si256(q1, _mm256_cmpeq_epi64(t1, z)))); }
// S に四目の筋がまるごと入っているか(Board::win と同じ)
static inline bool hasLine(u64 S){
	const u64 a = S & S >> 16; if (a & a >> 32) return true;
	const __m256i v = _mm256_set1_epi64x((long long)S); __m256i acc = _mm256_setzero_si256();
	for (int g = 0; g < 3; g++){ const __m256i d = ld(D1[g]), x = _mm256_and_si256(v, _mm256_srlv_epi64(v, d)); acc = _mm256_or_si256(acc, _mm256_and_si256(_mm256_and_si256(x, _mm256_srlv_epi64(x, _mm256_add_epi64(d, d))), ld(SM[g]))); }
	return !_mm256_testz_si256(acc, acc); }
// 手番側 me(即勝ちなし、つまり wm & mv = 0)が c(mv のマス)に打つと「すぐ置ける勝ちマス」ができるような c の全部。
//  - c の真上がもともと勝ちマス / 縦に 2 個並んだ上(段 3)に打つ / 横・斜めの筋で「me が 2 個、残り 2 マスがどちらも今置けるマス」の、その 2 マス
static inline u64 threatMoves(u64 me, u64 mv, u64 wm){
	const u64 r = mv & ((wm >> 16) | (LV2 & me << 16 & me << 32));
	const __m256i V = _mm256_set1_epi64x((long long)mv), T = _mm256_set1_epi64x((long long)(me | mv)); __m256i acc = _mm256_setzero_si256();
	for (int g = 0; g < 3; g++){ const __m256i d = ld(D1[g]), d2 = _mm256_add_epi64(d, d);
		const __m256i t = _mm256_and_si256(T, _mm256_srlv_epi64(T, d)), all = _mm256_and_si256(_mm256_and_si256(t, _mm256_srlv_epi64(t, d2)), ld(SM[g]));   // 4 マスとも me か mv
		const __m256i Vd = _mm256_srlv_epi64(V, d), x = _mm256_xor_si256(V, Vd), y = _mm256_and_si256(V, Vd);
		const __m256i odd = _mm256_xor_si256(x, _mm256_srlv_epi64(x, d2)), four = _mm256_and_si256(y, _mm256_srlv_epi64(y, d2));
		__m256i s = _mm256_andnot_si256(_mm256_or_si256(odd, four), all);                                    // mv のマスがちょうど 2 個(0 個 = me の四目は無い)
		s = _mm256_or_si256(s, _mm256_sllv_epi64(s, d)); s = _mm256_or_si256(s, _mm256_sllv_epi64(s, d2)); acc = _mm256_or_si256(acc, s); }
	return r | (hor(acc) & mv); }
// 4×4 の平面(16 ビット)の中の 10 本の筋
alignas(32) static const uint16_t PL[16] = {0x000f, 0x00f0, 0x0f00, 0xf000, 0x1111, 0x2222, 0x4444, 0x8888, 0x8421, 0x1248, 0xffff, 0xffff, 0xffff, 0xffff, 0xffff, 0xffff};
// p にまるごと入っている筋の共通部分(1 本も無ければ -1)
static inline int planeCommon(unsigned p){
	const __m256i v = _mm256_set1_epi16((short)p), L = _mm256_load_si256((const __m256i*)PL), m = _mm256_cmpeq_epi16(_mm256_and_si256(v, L), L);
	if (_mm256_testz_si256(m, m)) return -1;
	const u64 x = hor(_mm256_andnot_si256(L, m)); const unsigned y = (unsigned)(x | x >> 32); return (int)(~(y | y >> 16) & 0xffffu); }
// 今置けるマスを含まない集合 S の中の筋(空きマスを 1 つ以上含む)に、全部に共通する空きマスが無いことの、安い十分条件(段 3 と段 4 の平面だけを見る)
static inline bool noCommon(u64 S, u64 emp){
	const int a = planeCommon((unsigned)(S >> 48)), b = planeCommon((unsigned)(S >> 32) & 0xffffu);
	if (a >= 0 && (b >= 0 || !(a & (int)(emp >> 48)))) return true;
	return b >= 0 && !(b & (int)(emp >> 32 & 0xffff)); }
// erfast::judge_side(er1.hpp)が必ず -1(分からない)を返すと、安く分かるとき true。根拠は 報告.md の補題 J。
//  B・W = 石、rB・rW = リーチ(空きマスだけ)、emp = 空き、hand = 今置けるマス、useD = 定理 D を使う設定か(deep == 1)。石数 55 以下で使うこと
static inline bool judgeHopeless(u64 B, u64 W, u64 rB, u64 rW, u64 emp, u64 hand, bool attWhite, bool useD){
	if ((rB >> 32) & (emp >> 16) & 0xffff) return false;                                   // 黒の塔(段 3 がリーチで段 2 が空): 規則 B・B3 が成り立ちうる
	const u64 ev = emp & EVEN, shadow = ((rW & ev & ~hand) << 16) & emp;
	if (!hasLine(~(W | ev | shadow))) return false;                                        // 「白石・偶数段の空き・影」を 1 つも含まない筋があれば、白の規則は全部成り立たない
	if (!useD) return true;
	const u64 X = attWhite ? B : W, rX = attWhite ? rB : rW, fc = (rX & LV2 & (emp << 16)) << 16;   // 定理 D: 阻止側 X、致命柱の覆い fc
	return noCommon(~(X | hand | fc), emp); }
// 8 対称の像のうち (a, b) が辞書式に最小のもの(c_t_y48.hpp の canon と同じ値)
static inline u64 transpose16(u64 x){ u64 t = (x ^ x >> 3) & 0x0A0A0A0A0A0A0A0Aull; x ^= t ^ t << 3; t = (x ^ x >> 6) & 0x00CC00CC00CC00CCull; return x ^ t ^ t << 6; }
static inline void canon(u64 me, u64 you, u64& a, u64& b){
	const __m256i V = _mm256_set_epi64x((long long)transpose16(you), (long long)you, (long long)transpose16(me), (long long)me), nib = _mm256_set1_epi8(0x0f);
	const __m256i REV = _mm256_setr_epi8(0, 8, 4, 12, 2, 10, 6, 14, 1, 9, 5, 13, 3, 11, 7, 15, 0, 8, 4, 12, 2, 10, 6, 14, 1, 9, 5, 13, 3, 11, 7, 15);
	const __m256i SW = _mm256_setr_epi8(1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14);
	const __m256i lo = _mm256_and_si256(V, nib), hi = _mm256_and_si256(_mm256_srli_epi16(V, 4), nib), rl = _mm256_shuffle_epi8(REV, lo), rh = _mm256_shuffle_epi8(REV, hi);
	alignas(32) u64 r[4][4];
	_mm256_store_si256((__m256i*)r[0], V);
	_mm256_store_si256((__m256i*)r[1], _mm256_or_si256(rl, _mm256_slli_epi16(rh, 4)));                                // x の反転
	_mm256_store_si256((__m256i*)r[2], _mm256_shuffle_epi8(_mm256_or_si256(hi, _mm256_slli_epi16(lo, 4)), SW));       // y の反転
	_mm256_store_si256((__m256i*)r[3], _mm256_shuffle_epi8(_mm256_or_si256(rh, _mm256_slli_epi16(rl, 4)), SW));       // 両方
	unsigned __int128 best = (unsigned __int128)me << 64 | you;
	for (int k = 0; k < 4; k++) for (int t = 0; t < 2; t++){ const unsigned __int128 v = (unsigned __int128)r[k][t] << 64 | r[k][t + 2]; best = v < best ? v : best; }
	a = (u64)(best >> 64); b = (u64)best; }
// 手の並べ替えの点数(c_t_y48.hpp の score と同じ値)
static inline int score(u64 me, u64 you, int c){
	const __m256i vm = _mm256_set1_epi64x((long long)me), vy = _mm256_set1_epi64x((long long)you), z = _mm256_setzero_si256(), nib = _mm256_set1_epi8(0x0f), one = _mm256_set1_epi64x(1);
	const __m256i CNT = _mm256_setr_epi8(0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4, 0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4);
	auto part = [&](const u64* p){ const __m256i L = ld(p), m = _mm256_and_si256(L, vm), y = _mm256_and_si256(L, vy), u = _mm256_or_si256(m, y), m0 = _mm256_cmpeq_epi64(m, z), y0 = _mm256_cmpeq_epi64(y, z);
		const __m256i cnt = _mm256_sad_epu8(_mm256_add_epi8(_mm256_shuffle_epi8(CNT, _mm256_and_si256(u, nib)), _mm256_shuffle_epi8(CNT, _mm256_and_si256(_mm256_srli_epi16(u, 4), nib))), z);
		const __m256i val = _mm256_sub_epi64(_mm256_sllv_epi64(one, _mm256_add_epi64(cnt, cnt)), _mm256_andnot_si256(y0, one));   // 4^(石数) - (相手の筋なら 1)
		return _mm256_and_si256(val, _mm256_or_si256(m0, y0)); };
	__m256i s = part(CL8[c]); if (NCL[c] > 4) s = _mm256_add_epi64(s, part(CL8[c] + 4));                                          // 詰め物(全ビット 1)は両方の石を含むので 0 点(石が 2 色ともあるとき)
	const __m128i h = _mm_add_epi64(_mm256_castsi256_si128(s), _mm256_extracti128_si256(s, 1)); return (int)(_mm_cvtsi128_si64(h) + _mm_extract_epi64(h, 1)); }
} // namespace K2
// ======== ここまで m_k2_fast.hpp ========
// ======== ここから m_k2_judge.hpp ========
// er1.hpp の erfast::judge_side(..., deep = 0) と同じ値を、筋の一覧を作らずに求める(第 23 波 K2)。
// 前提: 静かな局面(どちらにも今置けるリーチが無い)。rB・rW = リーチ(空きマスだけ)。根拠は 報告.md の補題 J1〜J4。
// 使った言い換え(どれも erfast の定義の読み替え):
//  - 止まらない黒の集合(eff)= 「白石・BE・影」を含まない筋。1 本も無いことは hasLine(~(白 | BE | 影)) が偽。
//  - F1 は F4 に含まれる(全部の eff に共通する Q のマス q0 があれば、pairBlock(q0) は空の集まりについて成り立つ)。
namespace K2 {
static inline int linesIn(u64 S, u64* out){ // S に 4 マスとも入っている筋を書き出す
	const __m256i nS = _mm256_set1_epi64x((long long)~S), z = _mm256_setzero_si256(); int n = 0;
	for (int i = 0; i < 76; i += 4){ int m = _mm256_movemask_pd(_mm256_castsi256_pd(_mm256_cmpeq_epi64(_mm256_and_si256(_mm256_loadu_si256((const __m256i*)(erfast::LT.line + i)), nS), z)));
		while (m){ out[n++] = erfast::LT.line[i + __builtin_ctz(m)]; m &= m - 1; } }
	return n; }
// P ∪ Q に 4 マスとも入り、Q のマスをちょうど 1 個だけ含む横・斜めの筋について、その Q のマス全部(P と Q は交わらないこと)
static inline u64 exactlyOne(u64 P, u64 Q){
	const __m256i V = _mm256_set1_epi64x((long long)Q), T = _mm256_set1_epi64x((long long)(P | Q)); __m256i acc = _mm256_setzero_si256();
	for (int g = 0; g < 3; g++){ const __m256i d = ld(D1[g]), d2 = _mm256_add_epi64(d, d);
		const __m256i t = _mm256_and_si256(T, _mm256_srlv_epi64(T, d)), all = _mm256_and_si256(_mm256_and_si256(t, _mm256_srlv_epi64(t, d2)), ld(SM[g]));
		const __m256i Vd = _mm256_srlv_epi64(V, d), x = _mm256_xor_si256(V, Vd), y = _mm256_and_si256(V, Vd), x2 = _mm256_srlv_epi64(x, d2), y2 = _mm256_srlv_epi64(y, d2);
		__m256i s = _mm256_andnot_si256(_mm256_or_si256(y, y2), _mm256_and_si256(all, _mm256_xor_si256(x, x2)));   // 奇数個で、3 個ではない
		s = _mm256_or_si256(s, _mm256_sllv_epi64(s, d)); s = _mm256_or_si256(s, _mm256_sllv_epi64(s, d2)); acc = _mm256_or_si256(acc, s); }
	return hor(acc) & Q; }
// 対による阻止: L[0..n) のうち q0 を含まないものが、Q のマスを 2 個以上持ち、その Q の部分が互いに交わらないか
static inline bool pairBlock(const u64* L, int n, u64 Q, u64 q0){ u64 used = 0; for (int i = 0; i < n; i++){ if (L[i] & q0) continue; const u64 q = L[i] & Q; if (!(q & (q - 1)) || (q & used)) return false; used |= q; } return true; }
// 定理 B(黒の塔 col)。erfast::ruleB_tower と同じ
static inline bool towerB(u64 B, u64 emp, u64 hand, u64 rB, bool btm, int col_){
	const u64 col = erfast::COL0 << col_, Z = (rB >> 16) & emp, extra = ((rB & LV1 & (emp << 16)) << 16) & emp & ~col;
	const u64 N = (emp & EVEN & ~hand & ~col) | (col & (LV2 | LV3)) | extra, Qc = (hand & EVEN & ~col) | (hand & col & LV0), S = ~(B | N);
	if (hasLine(S & ~(Qc | Z))) return false;            // Qc のマスも Z のマスも持たない白の筋は、どう選んでも止まらない
	u64 L[76]; int n = linesIn(S, L), k = 0; for (int i = 0; i < n; i++){ const u64 z = L[i] & Z; if (!(z & (z - 1))) L[k++] = L[i]; }   // Z のマスを 2 個以上持つ筋は止まっている
	if (!k) return true;
	if (!btm) return pairBlock(L, k, Qc, 0);
	for (u64 t = Qc; t; t &= t - 1) if (pairBlock(L, k, Qc, t & -t)) return true;
	return false; }
// 戻り値: 1 = 攻め側(attWhite なら白)が勝つ、0 = 勝てない、-1 = 分からない
static inline int judge0(u64 B, u64 W, u64 rB, u64 rW, u64 emp, u64 hand, int st, bool attWhite){
	const bool btm = !(st & 1); const u64 ev = emp & EVEN, Q = hand & ev, BE = ev & ~hand, shadow = ((rW & BE) << 16) & emp;
	const u64 tw = (rB >> 32) & (emp >> 16) & 0xffff; const bool freeL = hasLine(~(W | ev | shadow));
	if (!tw && freeL) return -1;
	if (hand & (rB >> 16) & (rB >> 32) & ~(rW >> 16) & 0xffff) return erfast::judge_side(B, W, st + 1, attWhite, 0);   // 定理 B3 が関わる(空の柱に黒の段 2・3 のリーチ)のはまれ。もとの判定に任せる
	auto black = [&]{ for (u64 t = tw; t; t &= t - 1) if (towerB(B, emp, hand, rB, btm, __builtin_ctzll(t))) return true; return false; };
	if (!attWhite){
		if (tw && black()) return 1;
		if (freeL) return -1;
		const u64 U = ~(W | BE | shadow); u64 L[76]; const int n = linesIn(U, L);
		if (!n) return 0;
		if (btm) return pairBlock(L, n, Q, 0) ? 0 : -1;
		for (u64 t = Q; t; t &= t - 1) if (pairBlock(L, n, Q, t & -t)) return 0;
		return -1; }
	if (!freeL){
		const u64 U = ~(W | BE | shadow); u64 L[76]; const int n = linesIn(U, L); const bool wbe = hasLine(W | BE);
		if (!n){ if (wbe || erfast::pc(Q & (rW >> 16)) >= 2) return 1; const u64 q = exactlyOne(W | BE, Q); if (btm ? (q & (q - 1)) != 0 : q != 0) return 1; }
		else if (btm){ if (wbe && pairBlock(L, n, Q, 0)) return 1; }
		else { const u64 q = wbe ? Q : exactlyOne(W | BE, Q); for (u64 t = q; t; t &= t - 1) if (pairBlock(L, n, Q, t & -t)) return 1; } }
	return tw && black() ? 0 : -1; }
// ---- 定理 D つき(erfast::judge_side(..., deep = 1) と同じ値)。石数 22〜55 で使う ----
// 定理 D が成り立つには、相手(攻め側)の筋のうち「阻止側 X の石・今置けるマス・致命柱の覆い」を含まないもの全部が、1 つの確保マス e を共有しなければならない(報告.md の補題 J の (C))。
// 段 3・段 4 の平面だけの安い検査(noCommon)→ 全部の筋の共通部分 → もとの d_level の順に調べる。
static thread_local u64 dn0 = 0, dn1 = 0, dn2 = 0, dn3 = 0;
static inline u64 commonOf(u64 S){ const __m256i nS = _mm256_set1_epi64x((long long)~S), z = _mm256_setzero_si256(), one = _mm256_set1_epi64x(-1); __m256i acc = one;
	for (int i = 0; i < 76; i += 4){ const __m256i l = _mm256_loadu_si256((const __m256i*)(erfast::LT.line + i)); acc = _mm256_and_si256(acc, _mm256_or_si256(l, _mm256_xor_si256(_mm256_cmpeq_epi64(_mm256_and_si256(l, nS), z), one))); }
	const __m128i h = _mm_and_si128(_mm256_castsi256_si128(acc), _mm256_extracti128_si256(acc, 1)); return (u64)_mm_cvtsi128_si64(h) & (u64)_mm_extract_epi64(h, 1); }   // S に入っている筋全部の共通部分(1 本も無ければ全ビット 1)
static bool dFull(u64 B, u64 W, u64 rB, u64 rW, u64 emp, u64 hand, int st, bool blackBlocks){   // theoremD(c, blackBlocks) と同じ値
	erfast::Ctx c; c.black = B; c.white = W; c.empty = emp; c.hand = hand; c.Q = hand & EVEN; c.BE = emp & EVEN & ~hand; c.E = 64 - st; c.btm = !(st & 1); c.rB = rB; c.rW = rW; c.nb = c.nw = 0; c.SB[0] = c.SW[0] = 0;
	const __m256i vx = _mm256_set1_epi64x((long long)(blackBlocks ? B : W)), z = _mm256_setzero_si256(); u64* T = blackBlocks ? c.SW : c.SB; int n = 0;
	for (int i = 0; i < 76; i += 4){ for (int m = _mm256_movemask_pd(_mm256_castsi256_pd(_mm256_cmpeq_epi64(_mm256_and_si256(_mm256_loadu_si256((const __m256i*)(erfast::LT.line + i)), vx), z))); m; m &= m - 1){ const u64 e = erfast::LT.line[i + __builtin_ctz(m)] & emp; if (e) T[n++] = e; } }
	(blackBlocks ? c.nw : c.nb) = n; return erfast::theoremD(c, blackBlocks); }
static inline int judge1(u64 B, u64 W, u64 rB, u64 rW, u64 emp, u64 hand, int st, bool attWhite){
	const int r = judge0(B, W, rB, rW, emp, hand, st, attWhite); if (r >= 0) return r;
	const u64 X = attWhite ? B : W, rX = attWhite ? rB : rW, fc = (rX & LV2 & (emp << 16)) << 16, S = ~(X | hand);
	if (noCommon(S & ~fc, emp)) return -1;
	{ const u64 I = commonOf(S & ~fc); if (!(I & emp)) return -1; }                      // 共通の空きマスが無い(致命柱を使っても、使わなくても成り立たない)
	return dFull(B, W, rB, rW, emp, hand, st, attWhite) ? 0 : -1; }
} // namespace K2
// ======== ここまで m_k2_judge.hpp ========
static bool lastDone(u64 b){ for (int l = 0; l < LINES_NUM; l++) if ((b & LINES[l]) == LINES[l]) return true; return false; } // Z5: 筋完成済みか
static thread_local bool g_useAtlas = true;
static thread_local int ER1 = 1, ERPN = 44, QATT = 0, ABD = 1, ABD2 = 0; // ER1 = 片側の問いで使う、ERPN = df-pn の節点で使い始める石数、QATT = 今の問いの色
static thread_local int ERULE = 99; // 石数がこの値以上(55 以下)の局面で、最終盤の定理で勝敗を決める。44 = 45 手目から、99 = 使わない
static thread_local u64 atlasHits = 0;

// ================= 照合用 3 値 αβ(solver.cpp の solve をそのまま複製) =================
namespace AB {
static thread_local u64 nodes, nodeLimit; static thread_local bool aborted; static thread_local bool useAtlas = false; // 照合用は false(既存ソルバと同一)
}
static earlier::CompactAtlas* ATLAS = nullptr;
namespace AB {
struct E { u64 me, you; uint8_t v, m; };
static const int TTBITS = P1_ABTT; static thread_local E* TT; static thread_local uint8_t* TTM;
static inline u64 hsh(u64 a, u64 b){ u64 h = a * 0x9E3779B97F4A7C15ull ^ (b + 0xC2B2AE3D27D4EB4Full) * 0xFF51AFD7ED558CCDull; return (h ^ h >> 29) >> (64 - TTBITS); }
static bool (*vcfHook)(u64, u64) = nullptr; static thread_local int vcfMax = 50; static thread_local u64 vcfCalls = 0, vcfHits = 0;
#define AB_FAST 1
// 57 手目の判定表の形状(空きマス 8 個の集合)を、二分探索ではなくハッシュで引く
static thread_local u32* GX = nullptr; static thread_local u32 GXM = 0;
static inline u32 gh(u64 e){ return (u32)((e * 0x9E3779B97F4A7C15ull) >> 32); }
static void gxInit(){ size_t n = ATLAS->geometries.size(); size_t c = 1; while (c < n * 2) c <<= 1; GXM = (u32)c - 1; GX = (u32*)calloc(c, 4); for (size_t k = 0; k < n; k++){ u32 h = gh(ATLAS->geometries[k].empty) & GXM; while (GX[h]) h = (h + 1) & GXM; GX[h] = (u32)k + 1; } }
static int atlas56(u64 me, u64 you){ if (!GX) gxInit(); u64 empty = ~(me | you); u32 h = gh(empty) & GXM; while (true){ if (!GX[h]) throw std::runtime_error("missing compact geometry"); if (ATLAS->geometries[GX[h] - 1].empty == empty) break; h = (h + 1) & GXM; } return ATLAS->eval_at(ATLAS->geometries[GX[h] - 1], me, you); }
static int solve(u64 me, u64 you, int alpha, int beta){
	if (++nodes > nodeLimit){ aborted = true; return 0; }
	u64 occ = me | you; u64 mv = (occ << 16 | 0xffffull) & ~occ;
	if (!mv) return 0;
	if (Board::reach(me) & mv) return 1;
	u64 ry = Board::reach(you), oppwin = ry & mv;
	if (oppwin & (oppwin - 1)) return -1;
	u64 ok = (oppwin ? oppwin : mv) & ~(ry >> 16);
	if (!ok) return -1;
	int stc = __builtin_popcountll(occ);
	if (stc >= 63) return 0;
	if (useAtlas && !oppwin && stc == 56) return atlas56(me, you);
	u64 h = hsh(me, you); E& e = TT[h]; int ttm = -1;
	if (e.me == me && e.you == you){ int f = e.v & 3, v = ((e.v >> 2) & 3) - 1; ttm = e.m;
		if (f == 1) return v; if (f == 2){ if (v >= beta) return v; if (v > alpha) alpha = v; } else if (f == 3){ if (v <= alpha) return v; if (v < beta) beta = v; } }
	else if (ER1 && !oppwin && stc >= ERULE && stc < 56 && (alpha >= 0 || beta <= 0)){ // 幅 1 の窓: 手番側が勝つか(alpha >= 0)、相手が勝つか(beta <= 0)だけを問う
		bool meB = !(stc & 1), meAtt = alpha >= 0; int r = erfast::judge_side(meB ? me : you, meB ? you : me, stc + 1, meAtt != meB, stc >= ABD2 ? ABD : 0);
		if (r >= 0){ int v = r ? (meAtt ? 1 : -1) : 0; e.me = me; e.you = you; e.v = (r ? 1 : meAtt ? 3 : 2) | (v + 1) << 2; e.m = 0; return v; } }
	else if (!oppwin && stc >= ERULE && stc < 56){ int w; if (erfast::judge_mover(me, you, stc + 1, &w)){ e.me = me; e.you = you; e.v = 1 | (w + 1) << 2; e.m = 0; return w; } }
	int mvs[16], sc[16], n = 0, best = -2, a0 = alpha, bm; u64 rest = ok;
	if (ttm >= 0 && (ok >> ttm & 1)){ rest &= ~(1ull << ttm); }
	else if (!(ok & (ok - 1))){ ttm = __builtin_ctzll(ok); rest = 0; }
	else ttm = -1;
	bm = ttm;
	if (ttm >= 0){ int v = -solve(you, me | 1ull << ttm, -beta, -alpha); if (aborted) return 0; best = v; if (v > alpha) alpha = v; if (alpha >= beta) rest = 0; }
	if (rest){
		for (u64 t = rest; t; t &= t - 1){ int c = __builtin_ctzll(t), s = score(me, you, c), j = n++; while (j && sc[j-1] < s){ mvs[j] = mvs[j-1]; sc[j] = sc[j-1]; j--; } mvs[j] = c; sc[j] = s; }
		if (bm < 0) bm = mvs[0];
		for (int i = 0; i < n; i++){ int v = -solve(you, me | 1ull << mvs[i], -beta, -alpha); if (aborted) return 0; if (v > best){ best = v; bm = mvs[i]; if (v > alpha) alpha = v; if (alpha >= beta) break; } } }
	E& e2 = TT[h]; e2.me = me; e2.you = you; e2.v = (best >= beta ? 2 : best <= a0 ? 3 : 1) | (best + 1) << 2; e2.m = (uint8_t)bm;
	return best;
}
static void init(){ TT = (E*)calloc(1ull << TTBITS, sizeof(E)); TTM = (uint8_t*)calloc(1ull << TTBITS, 1); }
static void clear(){ memset(TT, 0, (1ull << TTBITS) * sizeof(E)); }
}

// ======== ここから K1_片側のF/m_k1_fast11.hpp(K1 の判定の第 11 版) ========
// 第 13 版(K1)+ (E16) 潰しながら受ける・(E17) 引き金を先に受ける(K4): 最終盤の定理 F‴ + (E4) + (E9) + (E10) + 定理 T の「基本形」を、片側の問いだけに、ビット並列で当てる判定。
//   X = 手番でない側(追従する側)、Y = 手番の側。前提: 四目がまだ無い。
//   使う形だけを選んだもので、選び方が見つかれば定理(S1 報告 §15.5・§15.8・§15.9、K4 の (E10))の条件を全部確かめてから答える。見つからなければ 0(分からない)。
//   依存: K2 の m_k2_fast.hpp(hasLine・reachAdd・D1・SM・hor)。使う前に K2::init() と K1F::init() を 1 回ずつ。
// 使い方: r = K1F::basic(X, Y, rX, emp, hand, xBlack, needWin, lv)
//   X・Y = 石、rX = X のリーチ(空きマスだけ)、emp = 空き、hand = 今置けるマス、xBlack = X が黒か(石数が奇数なら黒)。
//   needWin = X が攻め側か。戻り値 2 = X の勝ち、1 = Y は勝てない(needWin = false のときだけ返す)、0 = 分からない。
//   lv = 0: 軽い形(区域・「潰す塔 + C_Y」の (c′)・定理 T の C_Y 2 本以上 を使わない)、1: 全部(αβ の 50 石まで)、2: 区域 3 個まで、C_Y の候補も広げる(df-pn の子・孫)。
// 正しさの証明と、実装の集合と定理の文の対応は 報告_正しさ.md。

namespace K1F {
typedef unsigned long long u64;
constexpr u64 L1 = 0xffffull, L2 = L1 << 16, L3 = L1 << 32, L4 = L1 << 48, EV = L2 | L4, TOP = 0x0001000100010000ull, COL = 0x0001000100010001ull;
static inline int pc(u64 v){ return __builtin_popcountll(v); }
static inline int cz(u64 v){ return __builtin_ctzll(v); }
static inline bool two(u64 v){ return (v & (v - 1)) != 0; }                       // 2 個以上
static inline u64 below(u64 L){ return L >> 16 | L >> 32 | L >> 48; }             // L のどれかのマスより(同じ柱で)下のマス全部
static inline u64 fold(u64 x){ return (x | x >> 16 | x >> 32 | x >> 48) & L1; }   // マスの集合 → 柱の集合
#ifdef K1_CNT
static thread_local u64 cBasic = 0, cClose = 0, cReg = 0, cT = 0, cE4 = 0;
#define CNT(x) (++(x))
#else
#define CNT(x) ((void)0)
#endif
alignas(32) static thread_local u64 PAT[3][4];
static thread_local int g_kill = 0;                                                            // (使わない。前の版の設定との互換)
static thread_local int g_bs = 0;                                                              // X = 黒でも最初に FC を調べるか
static thread_local int g_e10p = 1;                                                            // (E10) で受け渡し先の「後」の柱 f(f1 が埋まっているもの)の f2 を、対に使わないか(1 = 使わない。証明が短くなる側)
static thread_local int g_ab = 3;                                                              // 1 = (E16) 潰しながら受ける、2 = (E17) 引き金を先に受ける と (E9) の {t2, p}(K4 の 定理E10_受け渡しの塔.md §6〜§8)。0 なら第 13 版と同じ
#ifndef K4BUG
#define K4BUG 0                                                                   // 検査用: わざと条件を 1 つ外す番号(m_k4_covb.cpp)。ふだんは 0
#endif
static thread_local int g_p2 = 1;                                                              // (E15) 段を重ねた対: 対に使った奇数段のマスの真上(降格したマス)を、あとの対に使うか
static thread_local int g_vl = 1;                                                              // 縦の筋の止まる条件: 1 = VL(Z のマスを 1 個でも含む。K4、main が確認)、2 = VK(潰す擬似の塔の柱。既定では使わない)、0 = 第 11 版と同じ
static thread_local int g_e10 = 1;                                                             // (E10) 受け渡しの塔 を使うか
static void init(){ for (int g = 0; g < 3; g++) for (int j = 0; j < 4; j++){ const int d = (int)K2::D1[g][j]; PAT[g][j] = 1ull | 1ull << d | 1ull << 2 * d | 1ull << 3 * d; } }
// ---- 筋のふるい(縦以外の 12 方向。ビット = 筋の始点、d = 間隔) ----
typedef __m256i V;
static inline V sr(V a, V d){ return _mm256_srlv_epi64(a, d); }
static inline V an(V a, V b){ return _mm256_and_si256(a, b); }
static inline V no(V a, V b){ return _mm256_andnot_si256(a, b); }                 // b のうち a でないもの
static inline V orr(V a, V b){ return _mm256_or_si256(a, b); }
static inline V set(u64 x){ return _mm256_set1_epi64x((long long)x); }
static inline bool any(V a){ return !_mm256_testz_si256(a, a); }
static inline V ge2(V v, V d, V d2){ const V w = sr(v, d), a = an(v, w), o = orr(v, w); return orr(orr(a, sr(a, d2)), an(o, sr(o, d2))); }   // 4 マスのうち 2 個以上が v に入る
static inline V ge1(V v, V d, V d2){ const V o = orr(v, sr(v, d)); return orr(o, sr(o, d2)); }                                    // 4 マスのうち 1 個以上が v に入る
static inline V spread(V s, V d, V d2){ s = orr(s, _mm256_sllv_epi64(s, d)); return orr(s, _mm256_sllv_epi64(s, d2)); }                      // 始点 → 筋の 4 マス
// S に 4 マスとも入っている筋を書き出す(縦も含む)
static inline int lines(u64 S, u64* out){
	int n = 0; u64 a = S & S >> 16; a &= a >> 32; for (; a; a &= a - 1) out[n++] = COL << cz(a);
	const V v = set(S); alignas(32) u64 t[4];
	for (int g = 0; g < 3; g++){ const V d = K2::ld(K2::D1[g]), x = an(v, sr(v, d)), r = an(an(x, sr(x, _mm256_add_epi64(d, d))), K2::ld(K2::SM[g]));
		if (!any(r)) continue; _mm256_store_si256((V*)t, r);
		for (int j = 0; j < 4; j++) for (u64 m = t[j]; m; m &= m - 1) out[n++] = PAT[g][j] << cz(m); }
	return n; }
// ---- 選び方 ----
struct Fz { u64 R = 0, Tn = 0, Te = 0, K = 0, Kp = 0, Cy = 0; u64 all() const { return R | Tn | Te | K | Kp | Cy; } };   // 凍結する柱(16 ビット): 残す塔 / 残す擬似の塔(t3 が先)/ 同(引き金が先、(E9))/ 潰す塔 / 潰す擬似の塔 / C_Y
struct Rg { int n = 0; int type[3]; signed char a[3], b[3], c[3]; u64 cols[3]; u64 all = 0; u64 sp[24]; int ns = 0; };   // 区域: 種類(0 = S33、1 = S44、2 = S341)、柱、マス全部、「Y が両方は取れない 2 マス」の一覧
// 残す塔 1 本の引き金: P = 引き金のマス、te = t2 と t4((E9) は t2 だけ)、t3、kind 0 = 受け渡しの塔、1 = 元の擬似の塔(t3 が先)、2 = (E9)(引き金が先)
struct Bt { u64 P = 0, te = 0, t3 = 0; int kind = 0; };
// 証人(選んだもの)。thm 0 = F‴、1 = T、2 = F‴ + (E10)(nr = 引き金の柱、D0 = 初めから降格したマス)。e4 = (E4)「先に揃う」でしか止まらない筋があったか、e10 = (E10) を使ったか、vl = 縦の筋の新しい条件(VL・VK)でしか止まらない筋があったか
struct Wit { int thm = 0; Fz f; Rg g; u64 D = 0; u64 pr[12]; int np = 0; u64 SW = 0, NW = 0, deep = 0, kind = 0; signed char tp[16]; bool e4 = false, e10 = false, vl = false, p2 = false; u64 nr = 0, D0 = 0; int ab = 0; u64 aw = 0, bz[4] = {}; int nb = 0; Bt bt[4]; };   // ab = 使った新しい止まり方(1 = (E16)、2 = (E17)、4 = (E9) の {t2, p})、aw = (E16) の W、bz = (E17) の z*(塔ごと。0 なら使っていない)、bt = その塔
static thread_local Wit g_w{};
struct Ch { u64 Tf, Nfix, ownS, D, noP, VS; u64 d2 = 0, c4 = 0; const Bt* bt = nullptr; int nb = 0; };                                        // 凍結で決まる集合: O から外すマス、N に足すマス、M* に足すマス、初めから降格するマス、対に使わないマス、縦の筋が止まっている柱(潰す擬似の塔)
struct Fail { u64 opt = 0, h = 0; int n = 0; u64 hs[3]; };                        // 失敗のとき: opt = 止めようのない筋の全部に共通する段 3 の柱、h = 止めようのない筋の 1 本、n = その本数(打ち切ったときは、そこまで)、hs = 初めの 3 本
// ---- 1 回の判定の間に変わらないもの ----
constexpr int MLN = 24;
struct Q { u64 X, Y, rX, emp, hand, Z, T3, BE, real; int mr, lv; bool s1, s2;                        // s1・s2 = FC・ML を作ったか
	// FC・ML: 「凍結した柱(段 3 が N に入るもの)か区域でしか止まらない筋」の、段 3 のマスの柱。1 本だけのものは FC にまとめ、2 本以上のものを ML に並べる(報告_正しさ.md 補題 6)
	u64 FC; uint16_t ML[MLN]; int nm;
	// 段 3 が N に入る柱の集合 G で止まらない筋の本数(FC の柱は 1 本と数える。2 本以上残れば 99)。op = その全部に共通する柱
	inline int unhit(u64 G, u64& op) const { const u64 r = FC & ~G; int n = r ? (two(r) ? 99 : 1) : 0; op = r ? (two(r) ? 0 : r) : T3 & ~G; for (int i = 0; i < nm; i++) if (!(ML[i] & G)){ n++; op &= ML[i]; } return n; } };
static inline u64 N0of(const Q& q){ return q.BE | (q.rX & q.BE & L2) << 16; }                                                      // 凍結なし・降格なしの N
// FC を作る。段 3 の柱が 1 本だけの筋は、その柱を凍結するしかない。(E4) は調べなくてよい: 空きの下にある空きは、その柱の段 1・2 だけなので、静かな局面(X に今置けるリーチが無い)で (E4) が働くのは段 2 が X のリーチのとき、つまり段 3 が影で N に入るときだけ
static inline void scan1(Q& q){
	const V vS = set(~(q.X | N0of(q))), vZ = set(q.Z), vP = set(q.hand), vT = set(q.T3 << 32), vZ1 = set(g_ab ? q.Z : 0), vE = set(q.T3 << 16 | q.T3 << 48); V acc = _mm256_setzero_si256();
	for (int g = 0; g < 3; g++){ const V d = K2::ld(K2::D1[g]), d2 = _mm256_add_epi64(d, d), x = an(vS, sr(vS, d));
		const V r = no(orr(orr(orr(ge2(vZ, d, d2), ge2(vP, d, d2)), ge2(vT, d, d2)), an(ge1(vZ1, d, d2), ge1(vE, d, d2))), an(an(x, sr(x, d2)), K2::ld(K2::SM[g]))); acc = orr(acc, spread(r, d, d2)); }     // 生きていて、N0 でも条件 2(Z が 2 個)でも条件 3(対)でも止まらず、段 3 の柱が 1 本以下の筋
	q.FC = K2::hor(acc) >> 32 & q.T3; q.s1 = true; }
// ML を作る。FC の柱を含む筋は、FC の柱を凍結すれば止まるので数えない。(E4) で止まりうる筋も数えない。ほかの筋の柱を全部含む筋も数えない
static void scan2(Q& q){
	const u64 Mx = (q.BE | q.Z | q.T3 << 32 | q.real << 16) & q.emp; int ce = -1; alignas(32) u64 t[4]; q.nm = 0; q.s2 = true;    // Mx = どの選び方の M* よりも大きい集合
	const V vS = set(~(q.X | N0of(q) | q.FC << 32)), vZ = set(q.Z), vP = set(q.hand), vT = set(q.T3 << 32), vZ1 = set(g_ab ? q.Z : 0), vE = set(q.T3 << 16 | q.T3 << 48);
	for (int g = 0; g < 3; g++){ const V d = K2::ld(K2::D1[g]), d2 = _mm256_add_epi64(d, d), x = an(vS, sr(vS, d)), r = an(ge2(vT, d, d2), no(orr(orr(ge2(vZ, d, d2), ge2(vP, d, d2)), an(ge1(vZ1, d, d2), ge1(vE, d, d2))), an(an(x, sr(x, d2)), K2::ld(K2::SM[g]))));
		if (!any(r)) continue; _mm256_store_si256((V*)t, r);
		for (int j = 0; j < 4; j++) for (u64 m = t[j]; m; m &= m - 1){ const u64 l = PAT[g][j] << cz(m), A = l >> 32 & q.T3; bool dup = false; for (int i = 0; i < q.nm && !dup; i++) dup = !(q.ML[i] & ~A); if (dup) continue;
			const u64 mm = Mx & below(l); if (mm){ if (ce < 0) ce = K2::hasLine(q.X | Mx); if (ce && K2::hasLine(q.X | mm)) continue; } if (q.nm < MLN) q.ML[q.nm++] = (uint16_t)A; } } }
// (E17) の条件 (B3) と (A4): t2 を含む t の筋 A と、「t3 ∈ N」でしか止まらない筋が、Y が t2 を打った時に両方とも残り 1 マスになりうるなら使わない(合わせて対を 1 つ含めばよい)。g_w の D・対・z* を見る
static bool mixB(const Q& q, const Ch& ch, const Rg* g){
	const u64 O = q.emp & ~ch.Tf & ~(g ? g->all : 0), U = O & EV & ~q.hand & ~g_w.D, N = U | ch.Nfix | ((q.rX & U & L2) << 16); const int ns = g ? g->ns : 0;
	auto cut = [&](u64 l){ for (int j = 0; j < g_w.np; j++) if ((l & g_w.pr[j]) == g_w.pr[j]) return true; return false; };
	auto open = [&](u64 l, u64 ex){ if ((l & q.X) || (l & N & ~ex) || cut(l)) return false; for (int j = 0; j < ns; j++) if ((l & g->sp[j]) == g->sp[j]) return false; return true; };
	for (int i = 0; i < ch.nb; i++){ const u64 z = g_w.bz[i], t3 = ch.bt[i].t3, t2 = t3 >> 16; if (!z) continue; if ((g_w.ab & 1) && (z << 16 & g_w.aw)) return false; u64 A[7]; int na = 0;
		for (int k = 0; k < 7; k++){ const u64 l = K2::CL8[cz(z)][k]; if ((l & t2) && !two(l & q.Z) && open(l, 0)) A[na++] = l; }
		if (na) for (int k = 0; k < 7; k++){ const u64 l = K2::CL8[cz(t3)][k]; if (!(l & t2) && !(l & q.Z & ~t3) && open(l, t3)) for (int x = 0; x < na; x++) if (!cut(A[x] | l)) return false; } }
	return true; }
// ---- 選んだ凍結(ch)と区域(g)で、Y の筋が全部止まるか(15.4 の条件 1〜5)----
// 止まれば true で、対と降格を g_w に残す。mr = あと何個まで区域を足せるか、want = 呼ぶ側が F.opt を使うか(使わないなら、見込みが無くなった時点でやめる)
static bool closeAll(const Q& q, const Ch& ch, const Rg* g, Fail& F, int mr, bool want){
	const u64 O = q.emp & ~ch.Tf & ~(g ? g->all : 0), U0 = O & EV & ~q.hand; const int ns = g ? g->ns : 0; u64 D = ch.D, M = 0; int ce = -1; F.opt = F.h = 0; F.n = 0; CNT(cClose); u64 P = q.hand & O & ~ch.noP, noA = 0, zz[4] = {}; int nx = 0; const bool hab = (ch.d2 && ch.c4) || ch.nb;              // P = 対に使う「今」のマス、noA = 「上」に使わないマス((E17) の z* の真上)
	auto e4 = [&](u64 l){ if (ce == 0) return false; const u64 m = M & below(l); if (!m) return false; if (ce < 0) ce = K2::hasLine(q.X | M); return ce && K2::hasLine(q.X | m); };   // (E4) 先に揃う(補題 3)。ce = X | M* に筋があるか(無ければ、どの l でも成り立たない)
	auto inReg = [&](u64 l){ for (int j = 0; j < ns; j++) if ((l & g->sp[j]) == g->sp[j]) return true; return false; };
	u64 L[76]; u64* pr = g_w.pr; int np = 0; u64 used = 0; alignas(32) u64 t[4]; const V vZ = set(q.Z); bool up = false;
	for (int it = 0; it < 6; it++){ bool chg = false;
		const u64 A = g_p2 ? (used & P & ~EV) << 16 & O & ~ch.noP & ~ch.D & ~noA : 0; u64 PA = P | A; const V vP = set(PA);      // A = もう一度対に使えるマス(対の相手が埋まった時点で、必ず置けるようになっている)
		const u64 U = U0 & ~D, N = U | ch.Nfix | ((q.rX & U & L2) << 16), S = ~(q.X | N); M = (U | q.Z | ch.ownS) & q.emp; ce = -1; u64 op = q.T3; bool ue = false, uv = false; int k = 0; const V vS = set(S); V sf[3];
		// (E16): l が潰す塔の d2 と C_Y の c4 を含む。(E17): l が残す塔の t2 か t4 と、引き金のマス z* を含む。要る降格・対に使わないマスを足す(降格が増えたら chg で、全部の筋を見直す)
		auto ab = [&](u64 l){
			if ((l & ch.d2) && (l & ch.c4)){ const u64 w = l & q.emp & ~ch.d2 & ~ch.c4, d1 = ch.d2 >> 16 & q.emp, ex = w | d1; bool no1 = (w & ~O) || (K4BUG == 1 ? w & used : ex & used); for (int i = 0; i < ch.nb; i++) no1 |= ch.bt[i].kind == 2 && (ch.bt[i].P & d1); if (no1) return false;
				const u64 nd = w << 16 & O & ~D; if (nd && K4BUG != 9) D |= nd, chg = true; P &= ~(K4BUG == 1 ? w : ex); PA &= ~(K4BUG == 1 ? w : ex); g_w.aw = w; nx |= 1; return true; }
			for (int i = 0; i < ch.nb; i++){ const Bt& b = ch.bt[i]; if (!(l & b.te)) continue; const u64 z = l & b.P; if (!z || two(z) || (z & ~O)) continue; if (b.kind == 2){ nx |= 4; return true; } if (zz[i] && zz[i] != z) continue;
				const u64 f2 = z & q.hand || K4BUG == 4 ? 0 : z >> 16 & q.emp, up = (z & EV ? (b.kind || K4BUG == 3 ? 0 : z << 32) : K4BUG == 5 ? 0 : z << 16) & O; if ((f2 | (K4BUG == 6 ? 0 : up)) & used) continue;
				zz[i] = z; if (up & ~D) D |= up, chg = true; P &= ~f2; if (K4BUG != 6) noA |= up; PA &= ~(f2 | noA); nx |= 2; return true; }
			return false; };
		// l が条件 1〜4 で止まらないとき: (E4) で止まるか。止まらなければ「止めようのない筋」として数え、やめてよければ true
		auto dead = [&](u64 l){ if (e4(l)){ ue = true; return false; } if (hab && (l & q.Z) && ab(l)) return false; if (!F.h) F.h = l; F.hs[F.n < 3 ? F.n : 2] = l; F.n++; op &= l >> 32; return (!want || !op) && (F.n > mr || !two(l >> 32 & q.T3)); };
		u64 a = S & S >> 16; a &= a >> 32; for (; a; a &= a - 1){ const u64 l = COL << cz(a); if (two(l & q.Z) || (ns && inReg(l))) continue; if (((g_vl & 1) && (l & q.Z)) || ((g_vl & 2) && (ch.VS & a & -a))){ if (e4(l)) ue = true; else uv = true; continue; } if (dead(l)) return false; }         // 縦の筋(置けるマスは 1 個まで)
		for (int gr = 0; gr < 3; gr++){ const V d = K2::ld(K2::D1[gr]), d2 = _mm256_add_epi64(d, d), x = an(vS, sr(vS, d)), r = no(ge2(vZ, d, d2), an(an(x, sr(x, d2)), K2::ld(K2::SM[gr]))), p = ge2(vP, d, d2), hd = no(p, r); sf[gr] = an(p, r);
			if (any(hd)){ _mm256_store_si256((V*)t, hd); for (int j = 0; j < 4; j++) for (u64 m = t[j]; m; m &= m - 1){ const u64 l = PAT[gr][j] << cz(m); if (ns && inReg(l)) continue; if (dead(l)) return false; } } }   // 対では止まらない筋
		if (F.h){ F.opt = it ? 0 : op; return false; }
		auto paired = [&](u64 l){ for (int j = 0; j < np; j++) if ((l & pr[j]) == pr[j]) return true; return ns && inReg(l); };
		for (int gr = 0; gr < 3; gr++) if (any(sf[gr])){ _mm256_store_si256((V*)t, sf[gr]);
			for (int j = 0; j < 4; j++) for (u64 m = t[j]; m; m &= m - 1){ const u64 l = PAT[gr][j] << cz(m); if (paired(l)) continue; if (!two(l & PA & ~used)){ if (dead(l)) return false; continue; } if (e4(l)){ ue = true; continue; } if (hab && (l & q.Z) && ab(l)) continue; L[k++] = l; } }
		if (F.h) return false;
		auto done = [&]{ g_w.D = D; g_w.np = np; g_w.e4 = ue; g_w.vl = uv; g_w.p2 = up; g_w.ab = nx; if (nx & 6){ g_w.nb = ch.nb; for (int i = 0; i < ch.nb; i++) g_w.bz[i] = zz[i], g_w.bt[i] = ch.bt[i]; } else { g_w.nb = 0; for (int i = 0; i < 4; i++) g_w.bz[i] = 0; } return !(nx & 2) || K4BUG == 7 || mixB(q, ch, g); };
		if (!k){ if (chg) continue; return done(); }
		// 対を決める: 選べるマスが少ない筋から。偶数段のマスを先に使う(奇数段のマスは真上が降格する)
		const u64 D0 = D;
		for (int left = k; left; left--){ int b = -1, bs = 99; for (int i = 0; i < k; i++) if (L[i]){ const int s = pc(L[i] & PA & ~used); if (s < bs){ bs = s; b = i; } }
			const u64 l = L[b]; L[b] = 0; if (paired(l)) continue;
			if (bs < 2 || np >= 8) return false;
			u64 a2 = l & PA & ~used, e = a2 & EV, o = a2 & ~EV, p = 0; if (e){ p = e & -e; e ^= p; } if (e) p |= e & -e;
			while (!two(p)){ const u64 x = o & -o; o ^= x; p |= x; D |= (x << 16) & O; }
			used |= p; up |= (p & A) != 0; pr[np++] = p; }
		if (D == D0 && !chg) return done(); }             // 降格が増えたら、増えたあとの N で全部の筋を見直す
	return false; }
// 区域を足す。a・b・c = 柱の番号(S33: a・b は段 2〜4 が空。S44: a・b は 4 マスとも空。S341: a は段 2〜4、b は 4 マス、c は段 4 だけが空)
static thread_local int g_rt = 1;                                                              // 区域の応じ方: 1 = τ′(第 23 波 K1)、0 = S1 の τ
static inline void addReg(Rg& g, int type, int a, int b, int c){
	const u64 A = COL << a, B = COL << b; const int i = g.n++; g.type[i] = type; g.a[i] = (signed char)a; g.b[i] = (signed char)b; g.c[i] = (signed char)c; g.cols[i] = 1ull << a | 1ull << b | (type == 2 ? 1ull << c : 0);
	g.all |= type == 0 ? ((A | B) & ~L1) : type == 1 ? (A | B) : ((A & ~L1) | B | (COL << c & L4));
	u64* s = g.sp + g.ns; int n = 0; s[n++] = (A | B) & L3; s[n++] = (A | B) & L4;                                    // 段 3 どうし、段 4 どうしは、Y が両方は取れない(補題 4。どちらの応じ方でも)
	if (g_rt){ s[n++] = A & (L3 | L4); s[n++] = B & (L3 | L4); s[n++] = (A & L2) | (B & L4); s[n++] = (A & L4) | (B & L2); if (type == 2) s[n++] = (B & L1) | (COL << c & L4); }   // τ′: 片方の段 2 と他方の段 4、同じ柱の段 3 と段 4、S341 の Q1 と C4 も
	else { s[n++] = A & (L2 | L3); s[n++] = B & (L2 | L3); }                       // τ: 同じ柱の段 2 と段 3
	if (type == 1) s[n++] = (A | B) & L1;                                          // S44: 段 1 どうしも
	g.ns += n; }
// 凍結 ch のもとで、区域に入れると必ず止まらない筋が出る柱(補題 7): その柱の段 2 か段 4 の 1 マスだけで止まっている筋(条件 2・3・(E4) でも止まらないもの)があるとき。
// 縦以外の筋は 1 つの柱に 1 マスしか無いので、区域の「両方は取れない 2 マス」(段 3 どうし・段 4 どうし・同じ柱の段 2 と段 3)でもおさえられない。区域を足すと N・M* は減るだけなので、どの区域の組でも成り立つ
static u64 badCols(const Q& q, const Ch& ch){
	const u64 O = q.emp & ~ch.Tf, U = O & EV & ~q.hand & ~ch.D, N = U | ch.Nfix | (q.rX & U & L2) << 16, M = (U | q.Z | ch.ownS) & q.emp, C = U & (q.T3 << 16 | q.T3 << 48); u64 bad = 0; int ce = -1; alignas(32) u64 t[4];
	const V vS = set(~q.X), vZ = set(q.Z), vP = set(q.hand & O), vN = set(N);
	for (int g = 0; g < 3; g++){ const V d = K2::ld(K2::D1[g]), d2 = _mm256_add_epi64(d, d), x = an(vS, sr(vS, d)), nd = sr(vN, d), o = orr(vN, nd), y = _mm256_xor_si256(vN, nd), o2 = sr(o, d2), y2 = sr(y, d2);
		const V r = no(orr(ge2(vZ, d, d2), ge2(vP, d, d2)), an(an(an(x, sr(x, d2)), K2::ld(K2::SM[g])), orr(no(o2, y), no(o, y2))));       // 生きていて、条件 2・3 で止まらず、N のマスがちょうど 1 個の筋
		if (!any(r)) continue; _mm256_store_si256((V*)t, r);
		for (int j = 0; j < 4; j++) for (u64 m = t[j]; m; m &= m - 1){ const u64 l = PAT[g][j] << cz(m), n = l & N & C; if (!n || (fold(n) & bad) || two(l >> 32 & q.T3) || (g_rt && ((n & L4 ? l >> 16 : l >> 48) & q.T3))) continue; const u64 mm = M & below(l); if (mm){ if (ce < 0) ce = K2::hasLine(q.X | M); if (ce && K2::hasLine(q.X | mm)) continue; } bad |= fold(n); } }
	return bad; }
// 区域つきの試し。G = 段 3 が N に入る柱、froz = 区域に使えない柱、g0 = 今までに選んだ区域、F0 = 本調べの失敗の記録(まだ本調べをしていなければ nullptr)。
// ML の筋で G にも選んだ区域にもおさえられていないものがあれば、その筋の段 3 の 2 柱を区域にするしかない(補題 6)。全部おさえてから本調べをする
static bool withReg(const Q& q, const Ch& ch, u64 G, u64 froz, const Rg& g0, const Fail* F0){
	u64 used = froz; for (int i = 0; i < g0.n; i++) used |= g0.cols[i];
	u64 tg = 0; int bc = 99, nu = 0; const int left = q.mr - g0.n; Fail F; CNT(cReg);
	for (int i = 0; i < q.nm; i++){ const u64 m = q.ML[i]; if (m & G) continue; bool in = false; for (int j = 0; j < g0.n; j++){ const u64 p = 1ull << g0.a[j] | 1ull << g0.b[j]; in |= (m & p) == p; } if (in) continue;
		const u64 u = m & ~used; const int c = pc(u); if (c < 2 || ++nu > left) return false; if (c < bc){ bc = c; tg = u; } }
	if (tg){ if (left <= 0) return false; }
	else { if (!F0){ F0 = &F; if (closeAll(q, ch, &g0, F, left, false)){ g_w.g = g0; return true; } if (!F.h || F.n > left) return false; }
		tg = F0->h >> 32 & q.T3 & ~used; if (left <= 0 || !two(tg)) return false; }
	const u64 e1 = q.emp & L1, a = tg & ~e1, k = tg & e1;
	const int nh = F0 ? (F0->n < 3 ? F0->n : 3) : 0;
	auto go = [&](int t, u64 x, u64 y, u64 z){ Rg g = g0; addReg(g, t, cz(x), cz(y), z ? cz(z) : 0);
		if (nh > 1){ int r = 0; for (int i = 0; i < nh; i++){ bool in = false; for (int j = g0.ns; j < g.ns; j++) in |= (F0->hs[i] & g.sp[j]) == g.sp[j]; r += !in; } if (r >= left) return false; }      // 本調べで残ったほかの筋が、残りの区域の数より多い
		return withReg(q, ch, G, froz, g, nullptr); };
	for (u64 x = a; x; x &= x - 1) for (u64 y = x & (x - 1); y; y &= y - 1) if (go(0, x & -x, y & -y, 0)) return true;
	for (u64 x = k; x; x &= x - 1) for (u64 y = x & (x - 1); y; y &= y - 1) if (go(1, x & -x, y & -y, 0)) return true;
	if (a && k){ const u64 k1 = (q.hand >> 48) & ~used; for (u64 x = a; x; x &= x - 1) for (u64 y = k; y; y &= y - 1) for (u64 z = k1; z; z &= z - 1) if (go(2, x & -x, y & -y, z & -z)) return true; }
	return false; }
// 定理 F‴((E9)・(E10) を含む)。D = 初めから降格するマス、reg = 区域を使うか、nr = 区域に使えない柱((E10) の引き金の柱)、fc = そのうち「まだ置けない段 3」の柱
static bool tryF(Q& q, const Fz& f, u64 D, u64& opt, bool reg, bool want, u64 nr = 0, u64 fc = 0, const Bt* bt = nullptr, int nb = 0){
	const u64 all = f.all(), G = f.R | f.Tn | f.Cy; opt = 0; u64 o = 0; int un = 0; const int mr = reg ? q.mr : 0;
	if (q.s1 && (q.FC & ~G)){ const u64 r = q.FC & ~G; opt = two(r) ? (q.lv > 1 ? r & -r : 0) : r; return false; }
	if (q.s1){ if (!q.s2) scan2(q); un = q.unhit(G, o); if (un){ opt = o ? o : q.lv > 1 ? (u64)q.ML[0] : 0; if (un > mr) return false; } }   // 柱の集合だけで分かる必要条件(補題 6)。un > mr は「区域 1 つで 1 本」と見た打ち切り(1 つで 2 本をおさえる組は捨てる)
	const Ch ch{all * TOP, G << 32 | (f.R | f.Te | f.K) << 48, f.Cy << 32 | f.K << 16 | f.K << 48, D, g_e10p ? fc << 16 : 0, f.Kp, (g_ab & 1) && f.Cy ? (f.K | (K4BUG == 2 ? f.Kp : 0)) << 16 : 0, (g_ab & 1) && (f.K | (K4BUG == 2 ? f.Kp : 0)) ? f.Cy << 48 : 0, bt, (g_ab & 2) ? nb : 0}; bool ok = false; Rg none;
	if (un) ok = withReg(q, ch, G, all | nr | badCols(q, ch), none, nullptr);
	else { Fail F; ok = closeAll(q, ch, nullptr, F, mr, want); if (ok) g_w.g.n = g_w.g.ns = 0, g_w.g.all = 0; else { opt = F.opt ? F.opt : q.lv > 1 ? F.h >> 32 & q.T3 : 0; if (F.h && F.n <= mr && two(F.h >> 32 & q.T3 & ~all & ~nr)){ if (!q.s1) scan1(q); if (!q.s2) scan2(q); ok = !(q.FC & ~G) && withReg(q, ch, G, all | nr | badCols(q, ch), none, &F); } } }
	if (ok){ g_w.f = f; g_w.thm = nr ? 2 : 0; g_w.e10 = nr != 0; g_w.nr = nr; g_w.D0 = D; } return ok; }
// (c′) X の生きた筋で空きが全部 M′ に入るものがあるか(rg = 区域のマス)
static inline bool cprime(const Q& q, const Fz& f, u64 D, u64 rg){
	const u64 O = q.emp & ~(f.all() * TOP) & ~rg, U = O & EV & ~q.hand & ~D;
	return K2::hasLine(q.X | U | q.Z | f.Cy << 32 | (f.K | f.Kp) << 16 | (f.K | f.Kp) << 48); }
// 定理 T。cw = W の柱、SW = 構造のマス、NW、one = 1 手型か。C_Y は「止めようのない筋」を止める柱を 1 本ずつ足す(left 本まで)
static bool tryT(const Q& q, u64 cw, u64 SW, u64 NW, bool one, u64 real, u64 Cy, int left){
	const u64 R = real & ~cw, dp = one ? Cy & q.emp & L1 : 0, G = R | Cy | (NW >> 32 & L1);             // 1 手型なら、C_Y の柱で段 1 が空のものは「深い柱」にする
	if (q.s1 && pc(q.FC & ~G) > left) return false;
	const Ch ch{(R | Cy) * TOP | SW | dp, (R | Cy) << 32 | (R | dp) << 48 | NW, Cy << 32, 0, 0, 0}; Fail F; CNT(cT);
	if (closeAll(q, ch, nullptr, F, left - 1, left > 0)){ g_w.f = Fz(); g_w.f.R = R; g_w.f.Cy = Cy; g_w.g = Rg(); g_w.thm = 1; g_w.e10 = false; g_w.SW = SW; g_w.NW = NW; g_w.deep = dp; g_w.kind = cw; return true; }
	if (!F.h || !left) return false;
	for (u64 a = (F.opt ? F.opt : F.h >> 32) & q.T3 & ~(R | cw | Cy); a; a &= a - 1) if (tryT(q, cw, SW, NW, one, real, Cy | (a & -a), left - 1)) return true;
	return false; }
// ---- (E10) 受け渡しの塔(K4。定理E10_受け渡しの塔.md)----
// 柱 b(段 2・3・4 が空)で、X の生きた筋の残余集合が {b3} ∪ P、P は X のリーチの真下のマス(Z)1〜2 個、「今置ける」か「まだ置けない段 3(その柱の段 2・3・4 が空)」のもの。
struct Op { u64 b, fc, pc, D; int kind; u64 P = 0; };                                         // b = 塔にする柱、fc = P のうち「まだ置けない段 3」の柱、pc = 今置けるマスの柱、D = 降格するマス、kind 0 = 本物、1 = 元の擬似の塔、2 = (E10)
static inline int ops10(const Q& q, u64 C, Op* o){
	u64 L[76]; int n = 0, m = 0; const V vX = set(q.X), vA = set(q.Z | C << 32), vC = set(C << 32), z0 = _mm256_setzero_si256(); alignas(32) u64 t[4];
	for (u64 z = q.Z; z; z &= z - 1) for (int h = 0; h < 8; h += 4){ const V r = no(vX, K2::ld(K2::CL8[cz(z)] + h)), ok = no(_mm256_cmpeq_epi64(an(r, vC), z0), _mm256_cmpeq_epi64(no(vA, r), z0));     // z を通る筋で、残りが Z と「柱 C の段 3」だけのもの(埋めの筋は全ビット 1 なので当てはまらない)
		int mk = _mm256_movemask_pd(_mm256_castsi256_pd(ok)); if (!mk) continue; _mm256_store_si256((V*)t, r); for (; mk; mk &= mk - 1) L[n++] = t[__builtin_ctz(mk)]; }
	for (int i = 0; i < n; i++){ const u64 r = L[i]; for (u64 t = r & C << 32; t; t &= t - 1){ const u64 t3 = t & -t, P = r ^ t3; if (!P || P & ~q.Z) continue; const int k = pc(P); if (k > 2) continue;
		const u64 nh = P & ~q.hand; if (nh & ~L3) continue; const u64 b = t3 >> 32, fc = nh >> 32, hc = fold(P & q.hand), D0 = (fc & q.emp) << 16;   // f1 が空なら f2 を降格
		auto add = [&](u64 D){ for (int j = 0; j < m; j++) if (o[j].b == b && !(o[j].fc & ~fc) && !(o[j].pc & ~hc) && !(o[j].D & ~D)) return; if (m < 32) o[m++] = {b, fc, hc, D, 2, P}; };
		if (k == 1 || (P & EV)) add(D0); else { const u64 p = P & -P; add(D0 | p << 16); add(D0 | (P ^ p) << 16); } } }
	return m; }
struct Tw { u64 real, ps; u64 trig[16]; };                                        // 塔にできる柱と、擬似の塔の引き金のマス
// ---- 本体 ----
static int basic(u64 X, u64 Y, u64 rX, u64 emp, u64 hand, bool xBlack, bool needWin, int lv = 1){
	CNT(cBasic); const u64 T3 = emp >> 16 & L1, real = rX >> 32 & T3, Z = rX >> 16 & emp, Zh = Z & hand; const bool tow = g_e10 ? Z != 0 : (real | Zh) != 0, rg = lv > 0;
	if (xBlack && !tow) return 0;                                                  // X = 黒は塔が奇数本要る。塔(本物・擬似・(E10))も定理 T の構造も、X のリーチの真下の空きマスを要る(補題 1)
	Q q; q.X = X; q.Y = Y; q.rX = rX; q.emp = emp; q.hand = hand; q.Z = Z; q.T3 = T3; q.BE = emp & EV & ~hand; q.real = real; q.lv = lv; q.mr = lv > 1 ? 3 : 2; q.s1 = q.s2 = false;
	const u64 w1 = real & rX >> 48, w2 = rX >> 16 & rX >> 32 & emp & L1; const bool tp = w1 | w2 || two(Zh);                       // tp = 定理 T の構造 (W1)・(W2)・(W3) がありうるか
	if (!xBlack || g_bs){ scan1(q); if (q.FC){ if (pc(q.FC) > (tp ? 5 + pc(real) : 3) || !(real | Zh | (Z & L3))) return 0; } }   // 凍結できる柱は、残す塔 2(黒は 3)+ C_Y 1 まで(定理 T は、残す塔全部 + W の 2 + C_Y 3 まで)。塔も構造も (E10) もありえなければ、凍結は 1 つもできない
	const u64 BE = q.BE;
	Fz f0; u64 op0 = 0; bool open = true;                                          // f0 = 凍結なし(X = 白)
	if (!xBlack){
		if (!needWin){ if (tryF(q, f0, 0, op0, rg, tow)) return 1; }
		else if (K2::hasLine(X | BE | Z)){ if (tryF(q, f0, 0, op0, rg, tow && rg)){ if (cprime(q, f0, g_w.D, g_w.g.all)) return 2; op0 = T3; } open = op0 != 0; }
		else op0 = T3;
		if (!tow) return 0; }
	Tw t; t.real = real; t.ps = 0; const int nc = rg ? 3 : 1; u64 w3a = 0, w3c = 0;
	for (u64 z = Zh; z; z &= z - 1){ const int c = cz(z); const u64 p = 1ull << c, nr = K2::reachAdd(X | p, Y, c); u64 m = (nr >> 32) & T3 & ~real & ~(1ull << (c & 15));   // p を足すとできる段 3 のリーチ = 擬似の塔
		for (; m; m &= m - 1){ const int k = cz(m); if (!(t.ps >> k & 1)){ t.ps |= 1ull << k; t.trig[k] = 0; } t.trig[k] |= p; }
		if (nr & Zh & ~(COL << (c & 15))){ w3a = p; w3c = nr & Zh; w3c &= -w3c; } }
	const u64 rl = real, kp = rl | t.ps;
	auto trigOK = [&](const Fz& f){ const u64 Tf = f.all() * TOP; for (u64 m = f.Tn | f.Te | f.Kp; m; m &= m - 1) if (!(t.trig[cz(m)] & ~Tf)) return false; return true; };
	auto keep = [&](Fz& f, u64 b){ if (rl & b) f.R |= b; else f.Tn |= b; };
	auto crush = [&](Fz& f, u64 b){ if (rl & b) f.K |= b; else f.Kp |= b; };
	auto e9D = [&](const Fz& f){ u64 D = 0; const u64 Tf = f.all() * TOP; for (u64 m = f.Te; m; m &= m - 1){ const u64 p = t.trig[cz(m)] & ~Tf; D |= (p & -p) << 16; } return D; };
	Bt bt[4];                                                                      // (E17)・(E9) の {t2, p} に渡す、残す擬似の塔の引き金(凍結した柱に無いもの。(E9) は使う引き金 1 個だけ)
	auto setp = [&](const Fz& f, u64 b, int kind){ int n = 0; const u64 Tf = f.all() * (kind == 2 ? TOP : COL); for (; b; b &= b - 1){ const int c = cz(b); u64 P = t.trig[c] & ~Tf; if (kind == 2) P &= -P; bt[n].P = P; bt[n].te = 1ull << (c + 16) | (kind == 2 ? 0 : 1ull << (c + 48)); bt[n].t3 = 1ull << (c + 32); bt[n++].kind = kind; } return n; };
	auto one = [&](Fz f, u64& op, bool want) -> bool { if ((f.Tn | f.Kp) && !trigOK(f)){ op = 0; return false; } if (tryF(q, f, 0, op, rg, want, 0, 0, bt, setp(f, f.Tn, 1))) return true;
		if (f.Tn){ f.Te = f.Tn; f.Tn = 0; u64 o2; if (tryF(q, f, e9D(f), o2, false, want, 0, 0, bt, setp(f, f.Te, 2))){ const u64 Tf = f.all() * TOP; for (u64 m = f.Te; m; m &= m - 1) g_w.tp[cz(m)] = (signed char)cz(t.trig[cz(m)] & ~Tf); return true; } op |= o2; } return false; };
	// 残す塔の組 fr に、潰す塔 1 本と C_Y 1 本を足す
	auto withB = [&](const Fz& fr, u64 op) -> bool { const u64 us = fr.R | fr.Tn; op &= ~us; if (op) for (u64 j = kp & ~us; j; j &= j - 1){ const u64 b = j & -j; for (u64 c = op & ~b; c; c &= c - 1){ Fz f = fr; crush(f, b); f.Cy = c & -c; u64 o; if (one(f, o, false)) return true; } } return false; };
	if (kp && !xBlack){
		if (two(kp)) for (u64 a = kp; a; a &= a - 1) for (u64 b = a & (a - 1); b; b &= b - 1){ Fz f; keep(f, a & -a); keep(f, b & -b); u64 op; if (one(f, op, (kp & ~(f.R | f.Tn)) != 0)) return 2; if (op && withB(f, op)) return 2; }
		if (!needWin){ if (op0 && withB(f0, op0)) return 1; }
		else if (rg && open && K2::hasLine(X | BE | Z | T3 << 32 | kp << 16 | kp << 48)) for (u64 j = kp; j; j &= j - 1){ const u64 b = j & -j;      // 残す塔が 0 本の形(潰す塔 + C_Y)で (c′)(補題 2)
			if (!K2::hasLine(X | BE | Z | (T3 & ~b) << 32 | b << 16 | b << 48)) continue;
			for (u64 c = op0 & ~b; c; c &= c - 1){ Fz f; crush(f, b); f.Cy = c & -c; if (!cprime(q, f, 0, 0) || !trigOK(f)) continue; u64 o; if (tryF(q, f, 0, o, true, false) && cprime(q, f, g_w.D, g_w.g.all)) return 2; } } }
	else if (kp){
		for (u64 a = kp; a; a &= a - 1){ Fz f; keep(f, a & -a); u64 op; if (one(f, op, two(kp))) return 2; if (op && withB(f, op)) return 2; }
		if (pc(kp) >= 3) for (u64 a = kp; a; a &= a - 1) for (u64 b = a & (a - 1); b; b &= b - 1) for (u64 c = b & (b - 1); c; c &= c - 1){ Fz f; keep(f, a & -a); keep(f, b & -b); keep(f, c & -c); u64 op; if (one(f, op, false)) return 2; } }
	if (tp){                                                                       // 定理 T の構造 (W1)・(W2)・(W3)
		for (u64 m = w1; m; m &= m - 1){ const u64 b = m & -m; if (tryT(q, b, b * TOP, b << 48, !(emp & b), real, 0, nc)) return 2; }
		for (u64 m = w2; m; m &= m - 1){ const u64 b = m & -m; if (tryT(q, b, b * COL, b << 32 | b << 48, true, real, 0, nc)) return 2; }
		if (w3a){ const u64 cw = (1ull << (cz(w3a) & 15)) | (1ull << (cz(w3c) & 15)); if (tryT(q, cw, w3a | w3a << 16 | w3c, 0, true, real, 0, nc)) return 2; if (tryT(q, cw, w3c | w3c << 16 | w3a, 0, true, real, 0, nc)) return 2; } }
	const u64 cb = T3 & ~kp; if (!g_e10 || !cb) return 0;
	Op o[32 + 16]; const int n = ops10(q, cb, o); if (!n) return 0; int m = n; for (u64 k = kp; k; k &= k - 1){ const u64 b = k & -k; o[m++] = {b, 0, 0, 0, (rl & b) ? 0 : 1}; }
	// (E10) を 1 本以上使う組。両立の条件: 凍結した柱が引き金の柱と重ならない、受け渡し先が重ならない、元の擬似の塔の引き金が残る
	auto put = [&](Fz& f, const Op& x, bool cr){ if (x.kind == 0) (cr ? f.K : f.R) |= x.b; else (cr ? f.Kp : f.Tn) |= x.b; };
	auto good = [&](const Fz& f, u64 fc, u64 nr){ const u64 all = f.all(); if (all & nr) return false; const u64 bad = all * TOP | fc * COL; for (u64 k = (f.Tn | f.Kp) & t.ps; k; k &= k - 1) if (!(t.trig[cz(k)] & ~bad)) return false; return true; };
	int nb = 0; auto setb = [&](int i, int j){ nb = 0; for (int k : {i, j}) if (k >= 0 && o[k].kind){ const u64 b = o[k].b; bt[nb].P = o[k].P; bt[nb].te = b << 16 | b << 48; bt[nb].t3 = b << 32; bt[nb++].kind = o[k].kind == 2 ? 0 : 1; } };   // 残す塔だけ(潰す塔には (E17) を使わない)
	auto trg = [&](const Fz& f, u64 fc){ for (int i = 0; i < nb; i++) if (bt[i].kind) bt[i].P = t.trig[cz(bt[i].t3) & 15] & ~((f.all() | fc) * COL); };                                      // 元の擬似の塔の引き金は、凍結した柱と受け渡し先の柱に無いもの
	auto run = [&](const Fz& f, u64 fc, u64 nr, u64 D, u64& op, bool want){ op = 0; if (!good(f, fc, nr)) return false; trg(f, fc); return tryF(q, f, D, op, rg, want, nr, fc, bt, nb); };
	auto cyl = [&](const Fz& fr, u64 fc, u64 nr, u64 D, u64 op){ for (u64 c = op & ~fr.all() & ~nr; c; c &= c - 1){ Fz f = fr; f.Cy = c & -c; u64 o2; if (run(f, fc, nr, D, o2, false)) return true; } return false; };   // C_Y を 1 本足す(潰す塔は fr に入っている)
	auto comp = [&](const Op& x, const Op& y){ return x.b != y.b && !(x.fc & (y.fc | y.pc)) && !(y.fc & x.pc); };
	if (xBlack){
		for (int i = 0; i < n; i++){ Fz f; put(f, o[i], false); setb(i, -1); u64 op; if (run(f, o[i].fc, o[i].fc | o[i].pc, o[i].D, op, m > 1)) return 2;
			if (op) for (int j = 0; j < m; j++) if (comp(o[i], o[j])){ Fz g = f; put(g, o[j], true); if (K4BUG == 8) setb(i, j); if (cyl(g, o[i].fc | o[j].fc, o[i].fc | o[i].pc | o[j].fc | o[j].pc, o[i].D | o[j].D, op)) return 2; } }
		for (int i = n; i < m; i++){ Fz f; put(f, o[i], false); if (f.Tn && !trigOK(f)) continue; setb(i, -1); trg(f, 0); u64 op; if (tryF(q, f, 0, op, rg, true, 0, 0, bt, nb)) return 2;                 // 残す塔は本物か元の擬似、潰す塔が (E10)
			if (op) for (int j = 0; j < n; j++) if (o[j].b != o[i].b){ Fz g = f; put(g, o[j], true); if (K4BUG == 8) setb(i, j); if (cyl(g, o[j].fc, o[j].fc | o[j].pc, o[j].D, op)) return 2; } } }
	else {
		for (int i = 0; i < n; i++) for (int j = i + 1; j < m; j++) if (comp(o[i], o[j])){ Fz f; put(f, o[i], false); put(f, o[j], false); setb(i, j); u64 op; if (run(f, o[i].fc | o[j].fc, o[i].fc | o[i].pc | o[j].fc | o[j].pc, o[i].D | o[j].D, op, false)) return 2; }
		if (!needWin && op0) for (int i = 0; i < n; i++){ Fz f; put(f, o[i], true); setb(-1, -1); if (cyl(f, o[i].fc, o[i].fc | o[i].pc, o[i].D, op0)) return 1; } }
	return 0; }
// 攻め側が勝つか: 1 / 0 / -1(分からない)
static inline int judge(u64 B, u64 W, u64 rB, u64 rW, u64 emp, u64 hand, int st, bool attWhite, int lv = 1){
	const bool xBlack = st & 1, attX = xBlack != attWhite; const int r = xBlack ? basic(B, W, rB, emp, hand, true, attX, lv) : basic(W, B, rW, emp, hand, false, attX, lv);
	return attX ? (r == 2 ? 1 : -1) : (r ? 0 : -1); }
} // namespace K1F
// ======== ここまで K1_片側のF/m_k1_fast11.hpp(K1 の判定の第 11 版) ========
// ======== ここから m_k2_ab.hpp ========
// 40 石以上の部分を「攻め側が勝つか」の 2 値で厳密に解く αβ(第 23 波 K2、第 2 版)。c_t_y48.hpp の AB::solve(幅 1 の窓)の置き換え。
// 値の約束: 節点の値 = 手番側が目的を達するか。攻め側の目的 = 四目を作る、守り側の目的 = 作らせない(引き分けでよい)。
// もとの AB::solve との違い(どれも答えは変わらない。木は変わる):
//  1. リーチを手ごとに差分で持つ(毎節点で 76 筋を見ない)。
//  2. 強制手(相手の勝ちマスを塞ぐ手・自殺手でない手が 1 つだけ)は、置換表を引かずに続けて打つ(settle)。
//  3. 置換表は 1 件 8 バイト・1 行(64 バイト)に 8 件。盤面全体を正確に照合する(下の「鍵」)。
//  4. 定理は、筋の一覧を作らない同値な判定(m_k2_judge.hpp)と、K1 の片側の F‴ 系の速い判定(k1_fast.hpp)。置換表より先に見る。56 石では表(atlas)より先に見る。
//  5. 節点では、まず全部の手の行き先を settle で調べ、1 つでもすぐ決まる勝ち方があればそこで終わる(深く読む前に全部を浅く見る)。LK2 石以下では 2 手先まで見る。
//  6. 残った手は「点数 - MOB × 相手の応手のうち決まっていないものの数」の順に読む。
// 使い方(外から見える形は第 1 版と同じ): init(行数の 2 の指数)、clear()、attW = 攻め側が白か、nodeLimit、solve(me, you, 手番側が攻め側か) → 攻め側が勝つか。打ち切りなら aborted。
namespace AB2 {
typedef unsigned long long u64;
static inline bool useAtlas(){ return ATLAS != nullptr; }
static thread_local u64 nodes = 0, nodeLimit = ~0ull; static thread_local bool aborted = false; static thread_local bool attW = false;
static thread_local int FLO = 36, FHI = 53, FLV = 50;      // K1 の片側の F‴ 系(k1_fast.hpp)を使う石数 FLO〜FHI。FLV 以下の石数では全部の形(lv = 1)、それより上は軽い形(lv = 0)
static thread_local int JFROM = 52, JTO = 62, LK = 58, LK2 = 40, MOB = 16, FOL = 16, NEGU = 4, BIG = 64;   // 調整した値(標本 A の局面で選んだ)
// ---- 歴史表(K5)---- 手の順番だけに使うので、答えには影響しない。
// HR[攻め側か][手]・HC[攻め側か][直前の手][手] = 「その手を試したとき、手番側が目的を達した割合」× 65536 の移動平均(長さ 2^8 と 2^6)。clear() では消さない(次の葉へも持ち越す)
static thread_local int HR[2][64], HC[2][64][64], HWR = 60, HWC = 30;
static inline void learn(int a, int l, int c, bool win){ int &r = HR[a][c], &k = HC[a][l][c]; if (win){ r += (65536 - r) >> 8; k += (65536 - k) >> 6; } else { r -= r >> 8; k -= k >> 6; } }
static const int FNN = 1 << 14; static thread_local u64 fneg[FNN];                                                                         // F‴ が言えなかった局面の覚え書き(128 KB)
// ---- 置換表 ----
// 鍵: A = (手番側の石 | 各柱のいちばん下の空き)、F = 満杯の柱。A と F で局面が決まる(満杯でない柱では、いちばん上の 1 が「空きの目印」、その下が石の色)。
// さらに A の最下位ビットは要らない(柱 0 が空なら目印で 1、空でなければ、その石の色は「手番側の石の数 = 石数の半分(切り捨て)」から決まる)。残り 63 + 16 = 79 ビット。
// 行の番号 BB ビット = (A の下 BB ビット) xor (残り 79 - BB ビットの混ぜ合わせ)。残りを丸ごと書いておくので、行の番号と合わせて局面が一意に決まる(ハッシュの衝突は起きない)。証明は 報告.md の補題 K。
#ifndef AB2WAY
#define AB2WAY 2          // 1 行の件数(8 = 64 バイト、4 = 32 バイト、2 = 16 バイト)
#endif
static const size_t ROWB = AB2WAY * 8;
static thread_local int BB = 16; static thread_local u64* TT = nullptr; static thread_local u64 BMASK = 0; static thread_local uint8_t cm[2][64];   // cm = 直前の手ごとに「前に切った応手」(順番だけに使う)
static void init(int bits){ BB = bits; BMASK = (1ull << BB) - 1; if (TT) _mm_free(TT); TT = (u64*)_mm_malloc((size_t)ROWB << BB, 64); memset(TT, 0, (size_t)ROWB << BB); memset(cm, 255, sizeof cm); memset(fneg, 0, sizeof fneg); }   // BB は 16 以上(79 - BB <= 63)
static void clear(){ memset(TT, 0, (size_t)ROWB << BB); memset(cm, 255, sizeof cm); memset(fneg, 0, sizeof fneg); }
static void clearHist(){ memset(HR, 0, sizeof HR); memset(HC, 0, sizeof HC); }
static inline u64* slot(u64 me, u64 occ, u64 mv, u64& key){ const u64 A = (me | mv) >> 1, F = occ >> 48, r = A >> BB | F << (63 - BB); u64 x = r * 0x9E3779B97F4A7C15ull; x ^= x >> 32; x *= 0xD6E8FEB86659FD93ull; key = r << 1; return TT + ((A ^ x >> (64 - BB)) & BMASK) * AB2WAY; }
#if AB2WAY == 8
static inline int probe(const u64* b, u64 key){ const __m256i k = _mm256_set1_epi64x((long long)key), one = _mm256_set1_epi64x(1), v0 = _mm256_load_si256((const __m256i*)b), v1 = _mm256_load_si256((const __m256i*)(b + 4));
	const int m = _mm256_movemask_pd(_mm256_castsi256_pd(_mm256_cmpeq_epi64(_mm256_andnot_si256(one, v0), k))) | _mm256_movemask_pd(_mm256_castsi256_pd(_mm256_cmpeq_epi64(_mm256_andnot_si256(one, v1), k))) << 4;
	return m ? (int)(b[__builtin_ctz(m)] & 1) : -1; }
// 大きな部分木は前の 4 件、小さい部分木は後ろの 4 件に、新しい順に入れる
static inline void put(u64* b, u64 key, bool v, bool big){ u64* p = big ? b : b + 4; const __m256i o = _mm256_load_si256((const __m256i*)p); _mm256_store_si256((__m256i*)p, _mm256_blend_epi32(_mm256_permute4x64_epi64(o, 0x90), _mm256_set1_epi64x((long long)(key | (u64)v)), 3)); }
#elif AB2WAY == 4
static inline int probe(const u64* b, u64 key){ const __m256i k = _mm256_set1_epi64x((long long)key), one = _mm256_set1_epi64x(1), v0 = _mm256_load_si256((const __m256i*)b);
	const int m = _mm256_movemask_pd(_mm256_castsi256_pd(_mm256_cmpeq_epi64(_mm256_andnot_si256(one, v0), k))); return m ? (int)(b[__builtin_ctz(m)] & 1) : -1; }
static inline void put(u64* b, u64 key, bool v, bool big){ u64* p = big ? b : b + 2; p[1] = p[0]; p[0] = key | (u64)v; }                            // 大きな部分木は前の 2 件、小さい部分木は後ろの 2 件
#else
static inline int probe(const u64* b, u64 key){ if ((b[0] & ~1ull) == key && b[0]) return (int)(b[0] & 1); if ((b[1] & ~1ull) == key && b[1]) return (int)(b[1] & 1); return -1; }
static inline void put(u64* b, u64 key, bool v, bool big){ b[big ? 0 : 1] = key | (u64)v; }
#endif
// ---- 節点 ----
struct Nd { u64 me, you, rm, ry, mv; u64 key; u64* b; int st; bool att, neg; signed char val; };   // rm・ry = リーチ(空きマスだけ)、att = 手番側が攻め側か、val = 値(-1 = 未定)。neg = settle で進めた手数の偶奇
static inline Nd child(const Nd& p, int c){ const u64 q = 1ull << c, m2 = p.me | q; Nd x; x.me = p.you; x.you = m2; x.rm = p.ry & ~q; x.ry = (p.rm | K2::reachAdd(m2, p.you, c)) & ~q; x.mv = (p.mv ^ q) | q << 16; x.st = p.st + 1; x.att = !p.att; x.neg = false; x.val = -1; return x; }
// 局面を、強制手の列の終わり(静かな節点か終局)まで進め、そこで定理・表・置換表で決まるかを見る。
// val は「はじめの手番側が目的を達するか」。決まらなければ -1 で、c は進めたあとの局面、c.neg は進めた手数の偶奇。前提: c.rm & c.mv = 0(手番側に即勝ちが無い)。この前提は自殺手を除いているので保たれる
static inline void settle(Nd& c, int& last){   // last = 最後に置いた石のマス(順番だけに使う)
	while (true){ ++nodes; const u64 ow = c.ry & c.mv; if (ow & (ow - 1)){ c.val = c.neg; return; }                      // 相手の勝ちマスが 2 個以上 → 手番側は失敗
		const u64 ok = (ow ? ow : c.mv) & ~(c.ry >> 16); if (!ok){ c.val = c.neg; return; }                                // 打つ手が全部自殺手 → 失敗
		if (c.st >= 63){ c.val = c.neg ^ !c.att; return; }                                                                // 最後の 1 マス。勝ちは無いので引き分け
		if (ow || !(ok & (ok - 1))){ if (!ow && c.st == 56 && useAtlas()){ const int v = AB::atlas56(c.me, c.you); c.val = c.neg ^ (c.att ? v == 1 : v >= 0); return; }
			const int m = __builtin_ctzll(ok); const u64 b = 1ull << m, m2 = c.me | b, r2 = (c.rm | K2::reachAdd(m2, c.you, m)) & ~b; c.me = c.you; c.you = m2; c.rm = c.ry & ~b; c.ry = r2; c.mv = (c.mv ^ b) | b << 16; c.st++; c.att = !c.att; c.neg = !c.neg; last = m; continue; }
		const u64 occ = c.me | c.you; const bool W2M = c.st & 1;                                                          // W2M = 白番
		if (c.st >= JFROM && c.st <= JTO){ const int r = K2::judge0(W2M ? c.you : c.me, W2M ? c.me : c.you, W2M ? c.ry : c.rm, W2M ? c.rm : c.ry, ~occ, c.mv, c.st, attW); if (r >= 0){ c.val = c.neg ^ ((r == 1) == c.att); return; } }
		if (c.st == 56 && useAtlas()){ const int v = AB::atlas56(c.me, c.you); c.val = c.neg ^ (c.att ? v == 1 : v >= 0); return; }
		c.b = slot(c.me, occ, c.mv, c.key); { const int v = probe(c.b, c.key); if (v >= 0){ c.val = c.neg ^ (v == 1); return; } }
		// K1 の判定: X = 手番でない側(c.you)。攻め側が X なら「X の勝ち」、攻め側が手番なら「手番は勝てない」が言えれば、どちらも手番側の失敗。
		// 置換表のあとに当てる(K4)。言えた答えは表に入れ、言えなかった局面は fneg に覚えて 2 度当てない(取り違えても「当てない」だけなので、答えには影響しない)
		if (c.st >= FLO && c.st <= FHI){ u64* fn = fneg + ((c.key >> 1 ^ c.key >> 17 ^ (u64)(c.b - TT) >> 3) & (FNN - 1)); const u64 fk = c.key | 1;
			if (*fn != fk){ const int r = K1F::basic(c.you, c.me, c.ry, ~occ, c.mv, W2M, !c.att, c.st <= FLV); if (c.att ? r != 0 : r == 2){ put(c.b, c.key, false, false); c.val = c.neg; return; } *fn = fk; } }
		return; } }
// settle のあと決まらなかった静かな節点。last = 直前の手のマス。戻り値 = 手番側が目的を達するか(aborted なら無意味)
static bool Q(const Nd& p, int last){
	if (nodes > nodeLimit){ aborted = true; return false; }
	const u64 n0 = nodes, ok = p.mv & ~(p.ry >> 16); const int side = p.st & 1, A = p.att; bool res = false; int mvs[16], sc[16], n = 0;
	for (u64 t = K2::threatMoves(p.me, p.mv, p.rm) & ok; t; t &= t - 1){ const int c = __builtin_ctzll(t); const u64 q = 1ull << c, th = (p.rm | K2::reachAdd(p.me | q, p.you, c)) & ((p.mv ^ q) | q << 16); if (th & (th - 1)){ put(p.b, p.key, true, false); return true; } }   // 二重リーチ
	for (u64 t = ok; t; t &= t - 1){ const int c = __builtin_ctzll(t); int s = K2::score(p.me, p.you, c); if (c == last + 16) s += FOL; if (cm[side][last] == c) s += FOL; s += (HR[A][c] * HWR + HC[A][last][c] * HWC) >> 16; int j = n++; while (j && sc[j-1] < s){ mvs[j] = mvs[j-1]; sc[j] = sc[j-1]; j--; } mvs[j] = c; sc[j] = s; }
	if (p.st <= LK){ Nd ch[16]; int ix[16], k2[16], la[16], m = 0;
		for (int k = 0; k < n; k++){ ch[k] = child(p, mvs[k]); la[k] = mvs[k]; settle(ch[k], la[k]); if (ch[k].val == 0){ res = true; learn(A, last, mvs[k], true); break; } }     // すぐ決まる勝ち方(相手が失敗する手)
		for (int k = 0; k < n && !res; k++){ Nd& x = ch[k]; if (x.val == 1){ learn(A, last, mvs[k], false); continue; } const u64 xo = x.mv & ~(x.ry >> 16); int u = __builtin_popcountll(xo);
			if (p.st <= LK2){ int un = 0; bool w = false; for (u64 t = xo; t; t &= t - 1){ int l2 = __builtin_ctzll(t); Nd g = child(x, l2); settle(g, l2); if (g.val == 0){ w = true; break; } if (g.val < 0) un++; }   // x の手番側の手を全部浅く見る
				if (w || !un){ const bool okk = w == x.neg; if (okk){ res = true; cm[side][last] = mvs[k]; } learn(A, last, mvs[k], okk); x.val = 1; continue; }                   // w: x の手番側が達する、!un: 達しない。x.neg なら x の手番側 = p の手番側
				u = un; }
			if (x.neg) u = NEGU; const int v = sc[k] - MOB * u; int j = m++; while (j && k2[j-1] < v){ k2[j] = k2[j-1]; ix[j] = ix[j-1]; j--; } k2[j] = v; ix[j] = k; }
		for (int j = 0; j < m && !res; j++){ const int k = ix[j]; const bool r = Q(ch[k], la[k]) ^ ch[k].neg; if (aborted) return false; if (!r){ res = true; cm[side][last] = mvs[k]; } learn(A, last, mvs[k], !r); } }
	else for (int k = 0; k < n; k++){ Nd x = child(p, mvs[k]); int l2 = mvs[k]; settle(x, l2); bool r = x.val == 1; if (x.val < 0){ r = Q(x, l2) ^ x.neg; if (aborted) return false; } if (!r){ res = true; cm[side][last] = mvs[k]; break; } }
	put(p.b, p.key, res, nodes - n0 >= (u64)BIG);
	return res; }
// 入口: 手番側 me が攻め側か(isOR)。戻り値 = 攻め側が勝つか。打ち切りなら aborted = true(戻り値は無意味)
static bool solve(u64 me, u64 you, bool isOR){ { static thread_local int lastAtt = -1; if (lastAtt != (int)attW){ if (lastAtt >= 0) clear(); lastAtt = attW; } }   // 表の鍵に攻め側の色は入っていないので、色が変わったら必ず消す
	const u64 occ = me | you, emp = ~occ; Nd x; x.me = me; x.you = you; x.mv = (occ << 16 | 0xffffull) & emp; x.rm = Board::reach(me) & emp; x.ry = Board::reach(you) & emp; x.st = __builtin_popcountll(occ); x.att = isOR; x.neg = false; x.val = -1; aborted = false;
	if (!x.mv) return false; if (x.rm & x.mv) return isOR; int last = 0; settle(x, last); if (x.val >= 0) return (x.val == 1) == isOR;
	const bool r = Q(x, last) ^ x.neg; return r == isOR; }
} // namespace AB2
// ======== ここまで m_k2_ab.hpp ========
// ======== ここから K5_強制手と定理/並べ方/m_main_why10_ls.hpp(主の理由つきの表 + K5 の並べ方) ========
// 「理由つきの表」を持つ αβ(第 23 波 主)。外から見える形は K2 の AB2(m_k2_ab.hpp、合成 v1)と同じ: init・clear・clearHist・attW・nodeLimit・nodes・aborted・solve。
// 木の作り方(強制手を進める settle、定理、並べ方、2 手先まで)は K2 の版のまま。違いは、証明に使った筋だけを条件にした表(埋まったマスが同じ局面なら、条件を満たすだけで同じ答えになる)を引くこと。
// 正しさは 主_定理/理由つきの表.md。K1F(k1_fast.hpp)の証人 g_w に「(E4) を使ったか」(e4)が要る(mk_k1w.py が足す)。
namespace AB2W {
typedef unsigned long long u64;
static inline bool useAtlas(){ return ATLAS != nullptr; }
static thread_local u64 nodes = 0, nodeLimit = ~0ull; static thread_local bool aborted = false; static thread_local bool attW = false;
static thread_local int FLO = 36, FHI = 55, FLV = 50;      // F‴ 系を使う石数。FLV 以下は全部の形、それより上は軽い形
static thread_local int JFROM = 44, JTO = 62, LK2 = 43, MOB = 16, FOL = 16, NEGU = 4, BIG = 64;
static thread_local int WLO = 36, WHI = 55, WMIN = 0, UTT = 1;   // 理由の表を使う石数、入れる部分木の大きさの下限、普通の置換表も使うか
static thread_local int HR[2][64], HC[2][64][64], HWR = 60, HWC = 30;
static inline void learn(int a, int l, int c, bool win){ int &r = HR[a][c], &k = HC[a][l][c]; if (win){ r += (65536 - r) >> 8; k += (65536 - k) >> 6; } else { r -= r >> 8; k -= k >> 6; } }
static const int FNN = 1 << 14; static thread_local u64 fneg[FNN];
// ---- 置換表(K2 の 2 件の形)----
static thread_local int BB = 16; static thread_local u64* TT = nullptr; static thread_local u64 BMASK = 0; static thread_local uint8_t cm[2][64];
static inline u64* slot(u64 me, u64 occ, u64 mv, u64& key){ const u64 A = (me | mv) >> 1, F = occ >> 48, r = A >> BB | F << (63 - BB); u64 x = r * 0x9E3779B97F4A7C15ull; x ^= x >> 32; x *= 0xD6E8FEB86659FD93ull; key = r << 1; return TT + ((A ^ x >> (64 - BB)) & BMASK) * 2; }
static inline int probe(const u64* b, u64 key){ if ((b[0] & ~1ull) == key && b[0]) return (int)(b[0] & 1); if ((b[1] & ~1ull) == key && b[1]) return (int)(b[1] & 1); return -1; }
static inline void put(u64* b, u64 key, bool v, bool big){ b[big ? 0 : 1] = key | (u64)v; }
// ---- 筋の集合 ----
// 256 ビットの下の半分 = 攻め側の筋 76 本、上の半分 = 守り側の筋 76 本。空いている上のビットに、柱の高さ(48 ビット)と攻め側の色を入れる
alignas(32) static thread_local __m256i GA[64], GD[64]; static thread_local __m128i LT[64], LTB[64][8], ALL;                      // GA[c]・GD[c] = c を通る筋(上の半分・下の半分)、LTB[c][i] = CL8[c][i] の筋の 1 ビット
struct RT { __m256i* T = nullptr; __m128i* G = nullptr; int B = 0;                                       // 理由の表。A = αβ の中、D = df-pn の節点
	void clear(){ memset(G, 0, 16ull << B); for (size_t i = 0; i < 8ull << B; i++) T[i] = _mm256_set1_epi64x(-1); }
	void init(int b){ if (T){ _mm_free(T); _mm_free(G); } B = b; T = (__m256i*)_mm_malloc(256ull << b, 64); G = (__m128i*)_mm_malloc(16ull << b, 64); clear(); } };
static thread_local RT TA, TD; static thread_local int DBB = 11, DDB = 14, LK = 0;                                                         // 行 = 8 件(前 4 件 = 攻め側が勝つ、後ろ 4 件 = 勝てない)。空きは全ビット 1(どの局面にも当てはまらない)
static inline __m128i lo(__m256i x){ return _mm256_castsi256_si128(x); } static inline __m128i hi(__m256i x){ return _mm256_extracti128_si256(x, 1); }
static inline __m256i mk(__m128i a, __m128i d){ return _mm256_inserti128_si256(_mm256_castsi128_si256(a), d, 1); }
static void whyInit(){ ALL = _mm_set_epi64x(0xfff, -1); for (int c = 0; c < 64; c++){ LT[c] = _mm_setzero_si128(); for (int i = 0; i < 8; i++){ LTB[c][i] = _mm_setzero_si128(); for (int l = 0; l < LINES_NUM; l++) if (LINES[l] == K2::CL8[c][i]) LTB[c][i] = l < 64 ? _mm_set_epi64x(0, (long long)(1ull << l)) : _mm_set_epi64x((long long)(1ull << (l - 64)), 0); LT[c] = _mm_or_si128(LT[c], LTB[c][i]); } GD[c] = mk(LT[c], _mm_setzero_si128()); GA[c] = mk(_mm_setzero_si128(), LT[c]); } }
static void whyTable(int bits){ DBB = bits; TA.init(bits); }
static void clear(){ memset(TT, 0, 16ull << BB); memset(cm, 255, sizeof cm); memset(fneg, 0, sizeof fneg); TA.clear(); if (TD.T) TD.clear(); }
static void lvInit();
static void init(int bits){ BB = bits; BMASK = (1ull << BB) - 1; if (TT) _mm_free(TT); TT = (u64*)_mm_malloc(16ull << BB, 64); whyInit(); lvInit(); whyTable(DBB); clear(); }
static void clearHist(){ memset(HR, 0, sizeof HR); memset(HC, 0, sizeof HC); }
static inline __m256i startG(){ return mk(ALL, _mm_setzero_si128()); }                                     // g = (攻め側に生きた筋, 守り側に死んだ筋)
static inline __m256i moveG(__m256i g, int c, bool att){ return att ? _mm256_or_si256(g, GA[c]) : _mm256_andnot_si256(GD[c], g); }
// ---- 節点 ----
enum { K_FAIL, K_END, K_FULL, K_WHY };                                                                      // 答えの出どころ: すぐ決まる負け、盤が埋まる、判定表・judge・置換表(局面全体が条件)、理由がもう分かっている(q)
struct Nd { __m256i g, q; __m128i c0, c1; u64 me, you, rm, ry, mv, key; u64* b; int st; bool att, neg, suc; signed char val, kind; };   // suc = 最後の局面の手番側が目的を達するか。ほかは K2 の版と同じ
// ---- 学習した手の並べ方(第 23 波 K5。K5_強制手と定理/並べ方/mk_order.py が作る)----
// 答えの正しさには関係しない: 残った子を深く読む順だけを決める。使うもの: 全体の CL・NCL(マスを通る筋)、この名前空間の Nd・HR・HC・cm
static thread_local bool LSORD = true; static thread_local int LSTO = 43;                                                            // 使うか(false なら、もとの並べ方と節点数まで同じ)、使う石数の上限
// 並べ方の点数の特徴(学習と実行で同じものを使う)。X = 手番側 me が c に打つ。rx・ry = 自分・相手のリーチ(空きマスだけ)。戻り値 = 立った特徴の番号の数(同じ番号が何度も出てよい)
static const int LNF = 104; static const uint8_t PT[9] = {0, 1, 2, 1, 3, 4, 2, 4, 5};
static inline int lfeats(u64 me, u64 you, u64 mv, u64 rx, u64 ry, int c, int last, int u, bool neg, bool cmf, uint8_t* out){ int n = 0; const u64 b = 1ull << c, X = me | b, mv2 = (mv ^ b) | b << 16, mv3 = mv2 << 16; const u64 emp = ~(X | you);
	auto dc = [&](int e){ return mv2 >> e & 1 ? 0 : mv3 >> e & 1 ? 1 : 2; }; auto cl = [&](int e){ return mv2 >> e & 1 ? 0 : (e >> 4 & 1) ? 2 : 1; };
	for (int i = 0; i < NCL[c]; i++){ const u64 L = CL[c][i]; const u64 x = L & me, y = L & you, e = L & emp;
		if (!y){ const int nx = __builtin_popcountll(x); if (nx == 2){ const int q = __builtin_ctzll(e); out[n++] = (q >> 4) * 3 + dc(q); if (rx >> q & 1) out[n++] = 90; if (ry >> q & 1) out[n++] = 91; if ((rx & (e << 16 | e >> 16))) out[n++] = 92; }
			else if (nx == 1){ const int q = __builtin_ctzll(e), r = 63 - __builtin_clzll(e); out[n++] = 12 + PT[cl(q) * 3 + cl(r)]; if (e & (rx | ry)) out[n++] = 101; } else if (nx == 0) out[n++] = 18 + __builtin_popcountll(e & mv2); }
		else if (!x){ const int ny = __builtin_popcountll(y); if (ny == 2){ const int q = __builtin_ctzll(e); out[n++] = 22 + (q >> 4) * 3 + dc(q); if (ry >> q & 1) out[n++] = 93; if (rx >> q & 1) out[n++] = 94; if ((ry & (e << 16 | e >> 16))) out[n++] = 102; } else if (ny == 1){ const int q = __builtin_ctzll(e), r = 63 - __builtin_clzll(e); out[n++] = 34 + PT[cl(q) * 3 + cl(r)]; if (e & (rx | ry)) out[n++] = 103; } } }
	const int t = c + 16; if (t < 64) for (int i = 0; i < NCL[t]; i++){ const u64 L = CL[t][i] & ~(1ull << t); const u64 x = L & X, y = L & you, e = L & emp;
		if (!x){ const int ny = __builtin_popcountll(y); if (ny == 2){ const int q = __builtin_ctzll(e); out[n++] = 40 + (q >> 4) * 3 + dc(q); if (ry >> q & 1) out[n++] = 95; } else if (ny == 1) out[n++] = 52; }
		else if (!y){ const int nx = __builtin_popcountll(x); if (nx == 3) out[n++] = 53; else if (nx == 2){ const int q = __builtin_ctzll(e); out[n++] = 54 + (q >> 4) * 3 + dc(q); if (rx >> q & 1) out[n++] = 96; } else out[n++] = 66; } }
	if (c < 32){ if (rx >> (c + 32) & 1) out[n++] = 97; if (ry >> (c + 32) & 1) out[n++] = 99; } if (c < 16){ if (rx >> (c + 48) & 1) out[n++] = 98; if (ry >> (c + 48) & 1) out[n++] = 100; }
	out[n++] = 67 + (c >> 4); out[n++] = 71 + (u > 9 ? 9 : u); if (neg) out[n++] = 81; if (c == last + 16) out[n++] = 82; if (cmf) out[n++] = 83;
	const u64 lb = 1ull << last; for (int i = 0; i < NCL[c]; i++) if (CL[c][i] & lb){ if (!(CL[c][i] & you)) out[n++] = 84; if (!(CL[c][i] & me)) out[n++] = 85; }
	return n; }
// 重みは 4 組 = (手番側が攻め側 0 / 守り側 2) + (白番なら 1)。どれも 1024 倍の整数。LSW = 特徴 104 個、LSN = 歴史表 HR・HC(65536 で 1)と、いまの点数 score(64 で 1)
static const int LSW[4][104] = {
	{1823, 0, 0, 1771, 761, 0, 1400, 1388, 934, 1294, 224, 238, 1067, 528, 455, 342, 331, 114, -58, 84, 119, 501, 1167, 0, 0, 1110, 432, 0, 581, 499, 715, 81, -174, -235, 593, 535, 204, 540, 383, -45, -232, 0, 0, -325, -323, 0, 220, -283, -382, -169, -15, -89, -63, -72, 138, 0, 0, 963, 46, 0, 409, 501, 538, 324, 328, 186, 79, -275, -145, 351, -66, -763, 848, 783, 249, -390, -769, -1069, -1381, -1637, -2066, -763, -208, 560, -170, -137, 0, 0, 0, 0, -1725, 186, 2607, -1435, -17, 201, -460, 949, 1647, 200, -221, -526, 964, -288},
	{1198, 0, 0, 1096, 705, 0, 643, 1055, 1216, 1751, 343, 162, 1224, 735, 614, 157, 770, 372, 251, 305, 253, 166, 1838, 0, 0, 1144, 267, 0, 594, 762, 845, -187, -376, 81, 503, 731, 208, 356, 446, 198, -934, 0, 0, -251, -229, 0, 333, -522, -585, -29, 201, -81, -8, -299, 2, 0, 0, 839, 382, 0, 43, 364, 240, 259, 97, 42, 64, -483, 25, 657, -137, -557, 687, 689, 496, -146, -522, -955, -1371, -1760, -2252, -557, -501, 499, 0, 42, 0, 0, 0, 0, -1600, 10, 1092, -671, 410, 118, -248, 1009, 1484, 131, 180, -487, 389, -343},
	{1737, 0, 0, 1697, 833, 0, 816, 1162, 967, 1472, 716, 134, 1267, 1017, 485, 248, 531, 224, 180, 255, 332, 455, 1082, 0, 0, 1394, 19, 0, 692, 291, 161, -225, 25, -100, 548, 516, 251, 359, -26, 216, -185, 0, 0, -519, -295, 0, 372, -148, -327, -264, 141, 4, -53, -285, 501, 0, 0, 847, 395, 0, -1, 299, 678, 569, 174, -164, 110, -160, -1, 403, -188, -651, 1066, 426, 66, -541, -903, -1235, -1551, -1826, -2242, -651, 48, 656, 104, -77, 0, 0, 0, 0, -1224, -48, 1174, -1236, 740, 232, 210, 880, 1172, -186, -51, -260, 359, -176},
	{1743, 0, 0, 1392, 1436, 0, 691, 1456, 1126, 1129, 303, 58, 1218, 767, 467, 10, 569, 93, -58, 76, 332, 314, 1281, 0, 0, 1292, 356, 0, 801, 1278, 543, 96, -289, -112, 481, 658, 230, 671, 308, 144, 92, 0, 0, 56, -58, 0, 13, -577, -359, -3, -293, -156, -11, 215, 565, 0, 0, 1121, 483, 0, 428, 584, 153, 739, 613, 54, 83, -292, -163, 449, -33, -383, 1130, 535, 182, -415, -636, -1190, -1445, -1665, -2192, -383, -144, 361, 0, -35, 0, 0, 0, 0, -2151, -106, 1855, -1197, 216, 43, -440, 885, 831, -85, 52, -358, 460, -298},
};
static const int LSN[4][3] = {{2508, 1659, 2894}, {1693, 657, 3306}, {2384, 1548, 2999}, {1563, 526, 3497}};
// p = 節点、c = 手、last = 直前の手、u = 2 手先までの読みで残った相手の応手の数、neg = 強制手のあと手番が入れ替わっている子、ks = K2::score(p.me, p.you, c)
static inline int lval(const Nd& p, int c, int last, int u, bool neg, int ks){ uint8_t f[56]; const int side = p.st & 1, k = (p.att ? 0 : 2) + side; const int n = lfeats(p.me, p.you, p.mv, p.rm, p.ry, c, last, neg ? 0 : u, neg, cm[side][last] == c, f); int s = 0; const int* w = LSW[k]; for (int i = 0; i < n; i++) s += w[f[i]];
	return s + (int)(((long long)HR[p.att][c] * LSN[k][0] + (long long)HC[p.att][last][c] * LSN[k][1]) >> 16) + (ks * LSN[k][2] >> 6); }
// ---- まとめ計算(K2、v3)---- 節点が持っている筋の集合(g = 生き死に、c1c0 = 筋ごとの石の数)から、手の点数と並べ方の点を作る。値はどれも前の式(K2::score、lval)と同じなので、木は変わらない
alignas(64) static thread_local uint8_t LI[64][8];                                                                      // マスを通る筋の番号(無い所は 76。76 番の点は 0)
static void lvInit(){ for (int c = 0; c < 64; c++){ memset(LI[c], 76, 8); int n = 0; for (int l = 0; l < LINES_NUM; l++) if (LINES[l] >> c & 1) LI[c][n++] = (uint8_t)l; } }
struct LV { u64 y[2], m[2], c0[2], c1[2]; alignas(32) uint8_t v[96];                                       // 手番側から見て y = 相手の石が無い筋、m = 自分の石が無い筋、c1c0 = 石の数、v = 筋の点
	inline int sc(int c) const { const uint8_t* L = LI[c]; return v[L[0]] + v[L[1]] + v[L[2]] + v[L[3]] + v[L[4]] + v[L[5]] + v[L[6]]; }
	inline int cnt(int l) const { const int j = l >> 6, i = l & 63; return (int)(c0[j] >> i & 1) | (int)(c1[j] >> i & 1) << 1; } };
// 筋の点: 相手の石なし → 4^(自分の石の数)、自分の石なし → 4^(相手の石の数) − 1、両方なし → 1、両方あり → 0
static inline void lineVals(const Nd& p, LV& w){ const __m128i aA = lo(p.g), aD = _mm_andnot_si128(hi(p.g), ALL);       // 守り側の石が無い筋、攻め側の石が無い筋
	_mm_storeu_si128((__m128i*)w.y, p.att ? aA : aD); _mm_storeu_si128((__m128i*)w.m, p.att ? aD : aA); _mm_storeu_si128((__m128i*)w.c0, p.c0); _mm_storeu_si128((__m128i*)w.c1, p.c1);
	const __m256i SH = _mm256_setr_epi8(0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3), BIT = _mm256_set1_epi64x((long long)0x8040201008040201ull), T = _mm256_setr_epi8(0, 0, 0, 0, 1, 4, 16, 64, 0, 3, 15, 63, 1, 4, 16, 64, 0, 0, 0, 0, 1, 4, 16, 64, 0, 3, 15, 63, 1, 4, 16, 64);
	for (int j = 0; j < 3; j++){ auto pl = [&](const u64* x, int b){ const int d = (int)(x[j >> 1] >> (j & 1) * 32); return _mm256_and_si256(_mm256_cmpeq_epi8(_mm256_and_si256(_mm256_shuffle_epi8(_mm256_set1_epi32(d), SH), BIT), BIT), _mm256_set1_epi8((char)b)); };
		_mm256_store_si256((__m256i*)(w.v + 32 * j), _mm256_shuffle_epi8(T, _mm256_or_si256(_mm256_or_si256(pl(w.c0, 1), pl(w.c1, 2)), _mm256_or_si256(pl(w.y, 4), pl(w.m, 8))))); } }
#ifdef K2_CHKAB
static thread_local u64 ckAb = 0, ckAbBad = 0, ckLv = 0, ckLvBad = 0;
#endif
// lval と同じ値。特徴の一覧(lfeats)を作らず、生きている筋だけを見て重みを足す
static inline int lvalF(const Nd& p, const LV& V, int c, int last, int u, bool neg, int ks){ const int side = p.st & 1, k = (p.att ? 0 : 2) + side; const int* w = LSW[k]; int s = 0;
	const u64 b = 1ull << c, mv2 = (p.mv ^ b) | b << 16, mv3 = mv2 << 16, emp = ~(p.me | p.you | b), rx = p.rm, ry = p.ry, rr = rx | ry; if (neg) u = 0;
	auto dc = [&](int e){ return mv2 >> e & 1 ? 0 : mv3 >> e & 1 ? 1 : 2; }; auto cl = [&](int e){ return mv2 >> e & 1 ? 0 : (e >> 4 & 1) ? 2 : 1; };
	auto fy = [&](int l){ return V.y[l >> 6] >> (l & 63) & 1; }; auto fm = [&](int l){ return V.m[l >> 6] >> (l & 63) & 1; };
	alignas(16) u64 a[2], t[2]; _mm_store_si128((__m128i*)a, LT[c]); for (int j = 0; j < 2; j++) for (u64 x = a[j] & (V.y[j] | V.m[j]); x; x &= x - 1){ const int l = j * 64 + __builtin_ctzll(x), n = V.cnt(l); const u64 e = LINES[l] & emp;      // c を通る筋
			if (fy(l)){ if (n == 2){ const int q = __builtin_ctzll(e); s += w[(q >> 4) * 3 + dc(q)]; if (rx >> q & 1) s += w[90]; if (ry >> q & 1) s += w[91]; if (rx & (e << 16 | e >> 16)) s += w[92]; }
				else if (n == 1){ const int q = __builtin_ctzll(e), r = 63 - __builtin_clzll(e); s += w[12 + PT[cl(q) * 3 + cl(r)]]; if (e & rr) s += w[101]; } else if (n == 0) s += w[18 + __builtin_popcountll(e & mv2)]; }
			else if (n == 2){ const int q = __builtin_ctzll(e); s += w[22 + (q >> 4) * 3 + dc(q)]; if (ry >> q & 1) s += w[93]; if (rx >> q & 1) s += w[94]; if (ry & (e << 16 | e >> 16)) s += w[102]; }
			else if (n == 1){ const int q = __builtin_ctzll(e), r = 63 - __builtin_clzll(e); s += w[34 + PT[cl(q) * 3 + cl(r)]]; if (e & rr) s += w[103]; } }
	if (c < 48){ _mm_store_si128((__m128i*)t, LT[c + 16]); for (int j = 0; j < 2; j++) for (u64 x = t[j] & (V.y[j] | V.m[j]); x; x &= x - 1){ const int l = j * 64 + __builtin_ctzll(x), hb = (int)(LINES[l] >> c & 1); const u64 e = LINES[l] & emp & ~(b << 16);   // 真上のマスを通る筋(縦の筋だけが c を含む)
			if (fm(l) && !hb){ const int n = V.cnt(l); if (n == 2){ const int q = __builtin_ctzll(e); s += w[40 + (q >> 4) * 3 + dc(q)]; if (ry >> q & 1) s += w[95]; } else if (n == 1) s += w[52]; }
			else if (fy(l)){ const int n = V.cnt(l) + hb; if (n == 3) s += w[53]; else if (n == 2){ const int q = __builtin_ctzll(e); s += w[54 + (q >> 4) * 3 + dc(q)]; if (rx >> q & 1) s += w[96]; } else s += w[66]; } } }
	if (c < 32){ if (rx >> (c + 32) & 1) s += w[97]; if (ry >> (c + 32) & 1) s += w[99]; } if (c < 16){ if (rx >> (c + 48) & 1) s += w[98]; if (ry >> (c + 48) & 1) s += w[100]; }
	s += w[67 + (c >> 4)] + w[71 + (u > 9 ? 9 : u)]; if (neg) s += w[81]; if (c == last + 16) s += w[82]; if (cm[side][last] == c) s += w[83];
	_mm_store_si128((__m128i*)t, LT[last]); for (int j = 0; j < 2; j++) for (u64 x = a[j] & t[j]; x; x &= x - 1){ const int l = j * 64 + __builtin_ctzll(x); if (fy(l)) s += w[84]; if (fm(l)) s += w[85]; }
	s += (int)(((long long)HR[p.att][c] * LSN[k][0] + (long long)HC[p.att][last][c] * LSN[k][1]) >> 16) + (ks * LSN[k][2] >> 6);
#ifdef K2_CHKAB
	ckLv++; if (s != lval(p, c, last, u, neg, ks)) ckLvBad++;
#endif
	return s; }
#ifdef K2_ABOLD   // もとの式に戻すスイッチ
#define K2LVAL(c, l, u, g, s) lval(p, c, l, u, g, s)
#else
#define K2LVAL(c, l, u, g, s) lvalF(p, V, c, l, u, g, s)
#endif
struct Chn { int n; unsigned char m[32]; u64 ry[30]; };                   // 強制手の列(理由を前の局面へ戻すのに使う)
// 筋ごとの石の数(4 で割った余り)c1c0 に 1 を足す・引く。残り 1 マスの筋 = c0 & c1。死んだ筋のうち空きのあるもの = 死んだ筋 & (c0 | c1)(石が 0 個の筋は死んでいない)
static inline void addC(__m128i& c0, __m128i& c1, int c){ const __m128i L = LT[c]; c1 = _mm_xor_si128(c1, _mm_and_si128(c0, L)); c0 = _mm_xor_si128(c0, L); }
static inline void subC(__m128i& c0, __m128i& c1, int c){ const __m128i L = LT[c]; c1 = _mm_xor_si128(c1, _mm_andnot_si128(c0, L)); c0 = _mm_xor_si128(c0, L); }
static inline Nd child(const Nd& p, int c){ const u64 q = 1ull << c, m2 = p.me | q; Nd x; x.g = moveG(p.g, c, p.att); x.c0 = p.c0; x.c1 = p.c1; addC(x.c0, x.c1, c); x.me = p.you; x.you = m2; x.rm = p.ry & ~q; x.ry = (p.rm | K2::reachAdd(m2, p.you, c)) & ~q; x.mv = (p.mv ^ q) | q << 16; x.st = p.st + 1; x.att = !p.att; x.neg = false; x.val = -1; return x; }
// ---- 理由 ----
// 攻め側が勝つ理由 = (生きている必要のある攻め側の筋, 死んでいる必要のある守り側の筋)。勝てない理由 = (死んでいる必要のある攻め側の筋, 生きている必要のある守り側の筋)
static inline unsigned lm(int c, u64 S){ const __m256i n = _mm256_set1_epi64x((long long)~(S | 1ull << c)), z = _mm256_setzero_si256(); return _mm256_movemask_pd(_mm256_castsi256_pd(_mm256_cmpeq_epi64(_mm256_and_si256(K2::ld(K2::CL8[c]), n), z))) | _mm256_movemask_pd(_mm256_castsi256_pd(_mm256_cmpeq_epi64(_mm256_and_si256(K2::ld(K2::CL8[c] + 4), n), z))) << 4; }   // c を通り、残り 3 マスが S に入る筋
static inline __m128i one(int e, u64 S){ return LTB[e][__builtin_ctz(lm(e, S) | 128)]; }                   // そのうちの 1 本(無ければ空)
static inline __m256i succ(__m256i r, int m, bool att){ return _mm256_andnot_si256(att ? GA[m] : GD[m], r); }   // 手番側が m で目的を達する: 相手の筋のうち m を通るものは、m に石が載って死ぬので条件から外れる
// 手番側がどう打っても失敗する局面の、手そのものについての条件: 手番側の「残り 1 マスが今置ける」筋は全部死んでいる。放っておくと負ける相手の勝ちマス(m = 進めた強制手。-1 なら全部の手)には、相手の生きた筋が要る
static __m256i failBase(__m128i c0, __m128i c1, u64 you, u64 mv, u64 ry, bool att, int m){ const u64 ow = ry & mv; __m128i U = _mm_setzero_si128(), V = U; for (u64 t = mv; t; t &= t - 1) V = _mm_or_si128(V, LT[__builtin_ctzll(t)]); V = _mm_and_si128(V, _mm_and_si128(c0, c1));
	if (ow & (ow - 1)) U = _mm_or_si128(one(__builtin_ctzll(ow), you), one(__builtin_ctzll(ow & (ow - 1)), you));
	else if (ow){ const int e = __builtin_ctzll(ow); U = one(e, you); if (m < 0) U = _mm_or_si128(U, one(e + 16, you)); }
	else for (u64 t = mv & (ry >> 16); t; t &= t - 1){ const int c = __builtin_ctzll(t); if (c != m) U = _mm_or_si128(U, one(c + 16, you)); }
	return att ? mk(V, U) : mk(U, V); }
static __m256i back(const Nd& e, const Chn& h, __m256i r, bool s){ if (!h.n) return r; __m128i c0 = e.c0, c1 = e.c1; u64 a = e.me, b = e.you, mv = e.mv; bool att = e.att;      // e = 列の終わりの局面。1 手ずつ戻す
	for (int i = h.n - 1; i >= 0; i--){ const int m = h.m[i]; const u64 q = 1ull << m; s = !s; att = !att; b ^= q; swap(a, b); mv = (mv ^ (q << 16)) | q; subC(c0, c1, m); r = s ? succ(r, m, att) : _mm256_or_si256(r, failBase(c0, c1, b, mv, h.ry[i], att, m)); } return r; }
// 局面全体が条件(定理 M′)。空きの無い筋は除く
static __m256i fullWhy(const Nd& c, bool aw){ const __m128i M = _mm_or_si128(c.c0, c.c1);
	__m128i la = lo(c.g), nd = hi(c.g), lap = la, ndp = nd; for (u64 t = c.att ? c.rm : c.ry; t; t &= t - 1) lap = _mm_or_si128(lap, LT[__builtin_ctzll(t)]); for (u64 t = c.att ? c.ry : c.rm; t; t &= t - 1) ndp = _mm_andnot_si128(LT[__builtin_ctzll(t)], ndp);
	return aw ? mk(la, _mm_and_si128(ndp, M)) : mk(_mm_and_si128(_mm_andnot_si128(lap, ALL), M), _mm_andnot_si128(nd, ALL)); }
// F‴ 系が成立した(手番側 Y の失敗)ときの条件。Y の死んだ筋のうち、作戦そのもの(N のマス・対・区域)で止まるものは、生きていてもよい
// X が必ず取るマス N(Y の筋は N のどれかを含めば止まる)と、X の生きた筋を全部条件に入れるか fullU(条件 5「先に揃う」・擬似の塔・(E9)・(E10)・定理 T・(c′) を使ったとき)
static inline u64 whyN(u64 rX, u64 emp, u64 hand, bool xBlack, int r, bool& fullU){ using namespace K1F; const auto& g = g_w; const Fz& f = g.f; u64 Tf, Nf, rg = 0;
	if (g.thm != 1){ Tf = f.all() * TOP; Nf = (f.R | f.Tn | f.Cy) << 32 | (f.R | f.Te | f.K) << 48; rg = g.g.all; }
	else { Tf = (f.R | f.Cy) * TOP | g.SW | g.deep; Nf = (f.R | f.Cy) << 32 | (f.R | g.deep) << 48 | g.NW; }
	const u64 O = emp & ~Tf & ~rg, U = O & EV & ~hand & ~g.D; fullU = g.ab || g.e4 || g.e10 || g.thm || (f.Tn | f.Te | f.Kp) || (!xBlack && r == 2 && !(f.R | f.Tn | f.Te)); u64 b3 = 0; if (g.ab & 2) for (int i = 0; i < g.nb; i++) if (g.bz[i]) b3 |= g.bt[i].t3; return (U | Nf | (rX & U & L2) << 16) & ~b3; }
static __m256i fWhy(const Nd& c, u64 emp, bool W2M, int r){ bool fu; const auto& g = K1F::g_w; const u64 N = whyN(c.ry, emp, c.mv, W2M, r, fu); const __m256i w = fullWhy(c, !c.att); __m128i V = c.att ? lo(w) : hi(w), U = c.att ? hi(w) : lo(w), K = _mm_setzero_si128();
	for (u64 t = N; t; t &= t - 1) K = _mm_or_si128(K, LT[__builtin_ctzll(t)]);
	for (int i = 0; i < g.np; i++) K = _mm_or_si128(K, _mm_and_si128(LT[__builtin_ctzll(g.pr[i])], LT[63 - __builtin_clzll(g.pr[i])]));
	if (g.thm != 1) for (int i = 0; i < g.g.ns; i++) K = _mm_or_si128(K, _mm_and_si128(LT[__builtin_ctzll(g.g.sp[i])], LT[63 - __builtin_clzll(g.g.sp[i])]));
	if (!fu){ u64 need = (c.ry & N & 0xffff0000ull) | (u64)((g.f.R | g.f.K) & 0xffff) << 32; const __m128i rem = _mm_andnot_si128(K, c.att ? lo(c.g) : _mm_andnot_si128(hi(c.g), ALL));     // 影のもと、塔、そして Z の 2 マスで止めた筋のための Z
		for (u64 a = (u64)_mm_cvtsi128_si64(rem), b = (u64)_mm_extract_epi64(rem, 1); a | b; ){ int l; if (a){ l = __builtin_ctzll(a); a &= a - 1; } else { l = 64 + __builtin_ctzll(b); b &= b - 1; } u64 z = LINES[l] & (c.ry >> 16) & emp; if (!(z & (z - 1))) z = c.ry >> 16; need |= z << 16; }
		U = _mm_setzero_si128(); for (u64 t = need & c.ry; t; t &= t - 1) U = _mm_or_si128(U, one(__builtin_ctzll(t), c.you)); }
	V = _mm_andnot_si128(K, V); return c.att ? mk(V, U) : mk(U, V); }
static inline __m256i whyOf(const Nd& c, const Chn& h){ const __m256i r = c.kind == K_WHY ? c.q : c.kind == K_FULL ? fullWhy(c, c.suc == c.att) : c.kind == K_FAIL ? failBase(c.c0, c.c1, c.you, c.mv, c.ry, c.att, -1) : c.att ? failBase(c.c0, c.c1, c.you, c.mv, 0, true, -1) : _mm256_setzero_si256(); return back(c, h, r, c.suc); }
// ---- 理由の表 ----
static thread_local u64 nWq = 0, nWh = 0, nWp = 0;
// 行の印: 高さのハッシュの別の 16 ビット(0 は空き)。先に印を見て、同じ高さの項目が無ければすぐ終わる
static inline u64 hashH(u64 h){ return h * 0x9E3779B97F4A7C15ull; } static inline short tagOf(u64 x){ return (short)(x >> 24 | 1); }
struct Key { __m256i w, l; };
static inline __m256i sig(u64 h, u64 a){ return _mm256_set_epi64x((long long)((~h & 0xffffffffffffull) << 12 | (a ^ 1) << 60), 0, (long long)(h << 12 | a << 60), 0); }
static inline __m256i sigc(u64 h, u64 a){ return _mm256_set_epi64x((long long)(h << 12 | a << 60), 0, (long long)((~h & 0xffffffffffffull) << 12 | (a ^ 1) << 60), 0); }
static inline u64 heights(u64 occ){ const u64 x = occ ^ occ >> 32; return ((x ^ x >> 16) & 0xffff) | (x & 0xffff0000ull) | occ >> 48 << 32; }          // 柱ごとの石の数(3 ビット × 16)
static inline Key keyOf(const Nd& c, u64 h){ Key k; __m256i w = c.g, l = c.g; for (u64 t = c.att ? c.rm : c.ry; t; t &= t - 1) w = _mm256_or_si256(w, GD[__builtin_ctzll(t)]); for (u64 t = c.att ? c.ry : c.rm; t; t &= t - 1) l = _mm256_andnot_si256(GA[__builtin_ctzll(t)], l); const __m256i s = sig(h, attW); k.w = _mm256_or_si256(w, s); k.l = _mm256_or_si256(l, s); return k; }
// 当たった項目の「生きている必要のある筋」を、いまの局面で本当に生きている筋に置き換える(リーチのマスを通るので満たしたと数えた筋は、そのリーチの筋に替える)。これをしないと、親へ戻したときに条件が弱くなりすぎる
static inline __m256i tight(__m256i r, const Nd& c, bool aw){ r = _mm256_and_si256(r, _mm256_set_epi64x(0xfff, -1, 0xfff, -1)); __m128i U = aw ? lo(r) : hi(r); const __m128i L = aw ? lo(c.g) : _mm_andnot_si128(hi(c.g), ALL), bad = _mm_andnot_si128(L, U); if (_mm_testz_si128(bad, bad)) return r;
	const bool mine = aw == c.att; U = _mm_and_si128(U, L); for (u64 t = mine ? c.rm : c.ry; t; t &= t - 1){ const int e = __builtin_ctzll(t); if (!_mm_testz_si128(bad, LT[e])) U = _mm_or_si128(U, one(e, mine ? c.me : c.you)); } return aw ? mk(U, hi(r)) : mk(lo(r), U); }
static inline int whyProbe(const RT& W, const Nd& c, __m256i& r){ const u64 h = heights(c.me | c.you), x = hashH(h); const size_t i0 = x >> (64 - W.B); unsigned m = _mm_movemask_epi8(_mm_cmpeq_epi16(W.G[i0], _mm_set1_epi16(tagOf(x)))) & 0x5555; if (!m) return -1;
	const __m256i* row = W.T + (i0 << 3); const Key k = keyOf(c, h); for (; m; m &= m - 1){ const int i = __builtin_ctz(m) >> 1; if (i < 4 ? _mm256_testc_si256(k.w, row[i]) : _mm256_testz_si256(k.l, row[i])){ r = tight(row[i], c, i < 4); return i < 4; } } return -1; }
static inline void whyPut(RT& W, u64 h, __m256i r, bool aw){ const u64 x = hashH(h); const size_t i0 = x >> (64 - W.B); __m256i* p = W.T + (i0 << 3) + (aw ? 0 : 4); short* g = (short*)(W.G + i0) + (aw ? 0 : 4); r = _mm256_or_si256(r, aw ? sig(h, attW) : sigc(h, attW)); const short tg = tagOf(x);
	for (int i = 0; i < 4; i++) if (g[i] == tg && _mm256_testc_si256(p[i], r)){ p[i] = r; return; } p[3] = p[2]; p[2] = p[1]; p[1] = p[0]; p[0] = r; g[3] = g[2]; g[2] = g[1]; g[1] = g[0]; g[0] = tg; }
// 局面を強制手の列の終わりまで進め、定理・表で決まるかを見る(K2 の settle と同じ約束。決まったら kind・suc・q も入れる)
static inline void settle(Nd& c, int& last, Chn& h){ h.n = 0; auto done = [&](bool s, int k){ c.val = c.neg ^ s; c.suc = s; c.kind = (signed char)k; };
	while (true){ ++nodes; const u64 ow = c.ry & c.mv, ok = (ow ? ow : c.mv) & ~(c.ry >> 16); if ((ow & (ow - 1)) || !ok) return done(false, K_FAIL);
		if (c.st >= 63) return done(!c.att, K_END);
		const u64 occ = c.me | c.you; const bool W2M = c.st & 1;
		if (ow || !(ok & (ok - 1))){ if (!ow && c.st == 56 && useAtlas()){ const int v = AB::atlas56(c.me, c.you); return done(c.att ? v == 1 : v >= 0, K_FULL); }
			const int m = __builtin_ctzll(ok); h.m[h.n] = (unsigned char)m; h.ry[h.n++] = c.ry; addC(c.c0, c.c1, m); const u64 b = 1ull << m, m2 = c.me | b, r2 = (c.rm | K2::reachAdd(m2, c.you, m)) & ~b; c.g = moveG(c.g, m, c.att); c.me = c.you; c.you = m2; c.rm = c.ry & ~b; c.ry = r2; c.mv = (c.mv ^ b) | b << 16; c.st++; c.att = !c.att; c.neg = !c.neg; last = m; continue; }
		auto judge = [&]() -> bool { if (c.st < JFROM || c.st > JTO) return false; const int v = K2::judge0(W2M ? c.you : c.me, W2M ? c.me : c.you, W2M ? c.ry : c.rm, W2M ? c.rm : c.ry, ~occ, c.mv, c.st, attW); if (v < 0) return false; done((v == 1) == c.att, K_FULL); return true; };
		if (c.st > FHI && judge()) return;
		if (c.st == 56 && useAtlas()){ const int v = AB::atlas56(c.me, c.you); return done(c.att ? v == 1 : v >= 0, K_FULL); }
		c.b = slot(c.me, occ, c.mv, c.key); __builtin_prefetch(c.b);
		if (c.st >= WLO && c.st <= WHI){ nWq++; const int v = whyProbe(TA, c, c.q); if (v >= 0){ nWh++; return done((v == 1) == c.att, K_WHY); } }
		if (UTT){ const int v = probe(c.b, c.key); if (v >= 0) return done(v == 1, K_FULL); }
		if (c.st >= FLO && c.st <= FHI){ u64* fn = fneg + ((c.key >> 1 ^ c.key >> 17 ^ (u64)(c.b - TT) >> 1) & (FNN - 1)); const u64 fk = c.key | 1;
			if (*fn != fk){ const int v = K1F::basic(c.you, c.me, c.ry, ~occ, c.mv, W2M, !c.att, c.st <= FLV); if (c.att ? v != 0 : v == 2){ c.q = fWhy(c, ~occ, W2M, v); if (UTT) put(c.b, c.key, false, false); return done(false, K_WHY); } *fn = fk; } }
		if (c.st <= FHI) judge();
		return; } }
// settle のあと決まらなかった静かな節点。戻り値 = 手番側が目的を達するか、R = その理由(aborted なら無意味)
static bool Q(const Nd& p, int last, __m256i& R){
	if (nodes > nodeLimit){ aborted = true; return false; }
	const u64 n0 = nodes, ok = p.mv & ~(p.ry >> 16); const int side = p.st & 1, A = p.att; bool res = false; int mvs[16], sc[16], ks[16], n = 0; __m256i acc = _mm256_setzero_si256();
	for (u64 t = K2::threatMoves(p.me, p.mv, p.rm) & ok; t; t &= t - 1){ const int c = __builtin_ctzll(t); const u64 q = 1ull << c, me2 = p.me | q, m2 = (p.mv ^ q) | q << 16, th = (p.rm | K2::reachAdd(me2, p.you, c)) & m2; if (th & (th - 1)){ if (UTT) put(p.b, p.key, true, false); __m128i c0 = p.c0, c1 = p.c1; addC(c0, c1, c); R = succ(failBase(c0, c1, me2, m2, th, !A, -1), c, A); return true; } }   // 二重リーチ
#ifdef K2_ABOLD   // もとの式に戻すスイッチ: 1 手ずつ K2::score を計算し、挿入ソートで並べる
	for (u64 t = ok; t; t &= t - 1){ const int c = __builtin_ctzll(t); const int s0 = K2::score(p.me, p.you, c); int s = s0; if (c == last + 16) s += FOL; if (cm[side][last] == c) s += FOL; s += (HR[A][c] * HWR + HC[A][last][c] * HWC) >> 16; int j = n++; while (j && sc[j-1] < s){ mvs[j] = mvs[j-1]; sc[j] = sc[j-1]; ks[j] = ks[j-1]; j--; } mvs[j] = c; sc[j] = s; ks[j] = s0; }
#else
	LV V; lineVals(p, V);
	{ alignas(32) short key[16]; int c1[16], k0[16]; _mm256_store_si256((__m256i*)key, _mm256_set1_epi16(-32768)); const int fc = last + 16, cf = cm[side][last], *hr = HR[A], *hc = HC[A][last];   // 点数 = K2::score + 直前の手の真上 + 決め手の記録 + 歴史表。大きい順、同点はマスの順
		for (u64 t = ok; t; t &= t - 1, n++){ const int c = __builtin_ctzll(t), s0 = V.sc(c), s = s0 + (c == fc ? FOL : 0) + (c == cf ? FOL : 0) + ((hr[c] * HWR + hc[c] * HWC) >> 16); key[n] = (short)(s << 4 | (15 - n)); c1[n] = c; k0[n] = s0; }
		const __m256i K = _mm256_load_si256((const __m256i*)key); for (int j = 0; j < n; j++){ const int r = __builtin_popcount(_mm256_movemask_epi8(_mm256_cmpgt_epi16(K, _mm256_set1_epi16(key[j])))) >> 1; mvs[r] = c1[j]; sc[r] = key[j] >> 4; ks[r] = k0[j]; } }
#ifdef K2_CHKAB
	{ const int n9 = n; int mv9[16], sc9[16], ks9[16]; { int n = 0; int *mvs = mv9, *sc = sc9, *ks = ks9;
	for (u64 t = ok; t; t &= t - 1){ const int c = __builtin_ctzll(t); const int s0 = K2::score(p.me, p.you, c); int s = s0; if (c == last + 16) s += FOL; if (cm[side][last] == c) s += FOL; s += (HR[A][c] * HWR + HC[A][last][c] * HWC) >> 16; int j = n++; while (j && sc[j-1] < s){ mvs[j] = mvs[j-1]; sc[j] = sc[j-1]; ks[j] = ks[j-1]; j--; } mvs[j] = c; sc[j] = s; ks[j] = s0; }
	} ckAb++; for (int j = 0; j < n9; j++) ckAbBad += mv9[j] != mvs[j] || sc9[j] != sc[j] || ks9[j] != ks[j]; }
#endif
#endif
	Nd ch[16]; Chn hh[16]; int ix[16], k2[16], la[16], us[16], m = 0; unsigned early = 0;                             // early = settle だけで「相手が達する」と決まった子(理由は、この節点が失敗したときだけ作る)
	for (int k = 0; k < n; k++){ ch[k] = child(p, mvs[k]); la[k] = mvs[k]; settle(ch[k], la[k], hh[k]); if (ch[k].val == 0){ res = true; R = succ(whyOf(ch[k], hh[k]), mvs[k], A); learn(A, last, mvs[k], true); break; } if (ch[k].val == 1) early |= 1u << k; }
	for (int k = 0; k < n && !res; k++){ Nd& x = ch[k]; if (x.val == 1){ learn(A, last, mvs[k], false); continue; } const u64 xo = x.mv & ~(x.ry >> 16); int u = __builtin_popcountll(xo);
		if (p.st <= LK2){ int un = 0; bool w = false; __m256i ra = _mm256_setzero_si256(), rs = ra; for (u64 t = xo; t; t &= t - 1){ const int c2 = __builtin_ctzll(t); int l2 = c2; Nd g = child(x, l2); Chn hg; settle(g, l2, hg); if (g.val == 0){ w = true; rs = succ(whyOf(g, hg), c2, x.att); break; } if (g.val < 0) un++; else if (!un) ra = _mm256_or_si256(ra, whyOf(g, hg)); }   // x の手番側の手を全部浅く見る
			if (w || !un){ const bool okk = w == x.neg; const __m256i r = back(x, hh[k], w ? rs : _mm256_or_si256(ra, failBase(x.c0, x.c1, x.you, x.mv, x.ry, x.att, -1)), w); if (okk){ res = true; cm[side][last] = mvs[k]; R = succ(r, mvs[k], A); } else acc = _mm256_or_si256(acc, r); learn(A, last, mvs[k], okk); x.val = 1; continue; }
			u = un; }
		us[m] = u; ix[m++] = k; }
	if (!res && m > 1){ const bool ls = LSORD && p.st <= LSTO; int o[16];                                // 深く読む順(K5)。浅い読みで決まらず 2 つ以上残ったときだけ、点数を計算して並べる
		for (int i = 0; i < m; i++){ const int k = ix[i]; const int v = ls ? K2LVAL(mvs[k], last, us[i], ch[k].neg, ks[k]) : sc[k] - MOB * (ch[k].neg ? NEGU : us[i]); int j = i; while (j && k2[j-1] < v){ k2[j] = k2[j-1]; o[j] = o[j-1]; j--; } k2[j] = v; o[j] = k; }
		for (int i = 0; i < m; i++) ix[i] = o[i]; }
	for (int j = 0; j < m && !res; j++){ const int k = ix[j]; __m256i r; const bool q = Q(ch[k], la[k], r), s = q ^ ch[k].neg; if (aborted) return false; r = back(ch[k], hh[k], r, q); if (!s){ res = true; cm[side][last] = mvs[k]; R = succ(r, mvs[k], A); } else acc = _mm256_or_si256(acc, r); learn(A, last, mvs[k], !s); }
	if (!res){ for (unsigned e = early; e; e &= e - 1){ const int k = __builtin_ctz(e); acc = _mm256_or_si256(acc, whyOf(ch[k], hh[k])); } R = _mm256_or_si256(acc, failBase(p.c0, p.c1, p.you, p.mv, p.ry, p.att, -1)); }
	if (UTT) put(p.b, p.key, res, nodes - n0 >= (u64)BIG);
	if (p.st >= WLO && p.st <= WHI && nodes - n0 >= (u64)WMIN){ whyPut(TA, heights(p.me | p.you), R, res == (bool)A); nWp++; }
	return res; }
// 入口(K2 の版と同じ)
static thread_local __m256i lastR;                                                                                      // 直前の solve の答えの理由(打ち切りのときは無意味)
static Nd mkNd(u64 me, u64 you, bool isOR){ const u64 occ = me | you, emp = ~occ; Nd x; x.me = me; x.you = you; x.mv = (occ << 16 | 0xffffull) & emp; x.rm = Board::reach(me) & emp; x.ry = Board::reach(you) & emp; x.st = __builtin_popcountll(occ); x.att = isOR; x.neg = false; x.val = -1; aborted = false; x.g = startG(); x.c0 = x.c1 = _mm_setzero_si128(); for (u64 t = occ; t; t &= t - 1) addC(x.c0, x.c1, __builtin_ctzll(t)); for (u64 t = me; t; t &= t - 1) x.g = moveG(x.g, __builtin_ctzll(t), isOR); for (u64 t = you; t; t &= t - 1) x.g = moveG(x.g, __builtin_ctzll(t), !isOR); return x; }
static bool solve(u64 me, u64 you, bool isOR){ { static thread_local int lastAtt = -1; if (lastAtt != (int)attW){ if (lastAtt >= 0) clear(); lastAtt = attW; } } Nd x = mkNd(me, you, isOR);
	lastR = _mm256_setzero_si256(); if (!x.mv) return false; if (u64 z = x.rm & x.mv){ const __m128i l = one(__builtin_ctzll(z), me); lastR = isOR ? mk(l, _mm_setzero_si128()) : mk(_mm_setzero_si128(), l); return isOR; }
	int last = 0; Chn h; settle(x, last, h); if (x.val >= 0){ lastR = whyOf(x, h); return (x.val == 1) == isOR; }
	__m256i R; const bool q = Q(x, last, R); if (!aborted) lastR = back(x, h, R, q); return (q ^ x.neg) == isOR; }
// ---- df-pn の節点で使う入口。aw = 攻め側が勝つか ----
static thread_local u64 nDq = 0, nDh = 0, nDs = 0, nDf = 0; static thread_local u64 SMALL = 2000;
static int dwProbe(u64 me, u64 you, bool isOR, __m256i& r){ nDq++; const int v = whyProbe(TD, mkNd(me, you, isOR), r); if (v >= 0) nDh++; return v; }
static void dwPut(u64 me, u64 you, __m256i r, bool aw){ whyPut(TD, heights(me | you), r, aw); }
// 答えが分かっている局面の理由: 表 → 小さい αβ で解き直す → 局面全体
static __m256i dwWhy(u64 me, u64 you, bool isOR, bool aw){ __m256i r; const Nd x = mkNd(me, you, isOR); if (whyProbe(TD, x, r) == (int)aw) return r;
	const u64 lim = nodeLimit; nodeLimit = nodes + SMALL; const bool v = solve(me, you, isOR); const bool ok = !aborted; nodeLimit = lim; aborted = false; if (ok && v == aw){ nDs++; dwPut(me, you, lastR, aw); return lastR; } nDf++; return fullWhy(x, aw); }
// df-pn の節点の理由。成功 = 手番側が mv0 で目的を達する(子の理由から)、失敗 = 全部の子の理由の和
static __m256i dwSucc(u64 me, u64 you, bool isOR, int c){ return succ(dwWhy(you, me | 1ull << c, !isOR, isOR), c, isOR); }
static __m256i dwFail(u64 me, u64 you, bool isOR, u64 ok){ const Nd x = mkNd(me, you, isOR); const u64 ow = x.ry & x.mv; __m256i r = failBase(x.c0, x.c1, you, x.mv, x.ry, isOR, ow ? __builtin_ctzll(ow) : 64); for (; ok; ok &= ok - 1) r = _mm256_or_si256(r, dwWhy(you, me | 1ull << __builtin_ctzll(ok), !isOR, !isOR)); return r; }
} // namespace AB2W
// ======== ここまで K5_強制手と定理/並べ方/m_main_why10_ls.hpp(主の理由つきの表 + K5 の並べ方) ========
#ifndef K2_NEWAB
#define K2_NEWAB 1
#endif
// ================= 終端判定(手番側視点: 1 勝, -1 負, 0 引分, 2 未定) =================
static thread_local int J1 = 0;     // df-pn の子・孫で、F‴ を当てる石数でも前からの定理(judge1)を使うか。0 なら F‴ を当てない石数でだけ使う
static thread_local int FPLV = 2;   // df-pn の子・孫で使う F‴ の形(2 = いちばん広い形)
static thread_local u64 chkJ = 0, chkJbad = 0, chkJhit = 0, chkV = 0, chkVbad = 0, chkVab = 0;   // K2_CHECK(もとの関数との照合)用
// K2: リーチ(空きマスだけ)wm・wy を受け取る形。term(下)と同じ値を返す
static inline int term2(u64 me, u64 you, u64 mv, u64 wm, u64 wy, u64& ok, int flo = 99, int jlo = 0){   // flo 石以上で K1 の F‴、jlo 石以上で judge1 を使う
	if (!mv) return 0; if (wm & mv) return 1;
	const u64 ow = wy & mv; if (ow & (ow - 1)) return -1;
	ok = (ow ? ow : mv) & ~(wy >> 16); if (!ok) return -1;
	const u64 occ = me | you; const int st = __builtin_popcountll(occ); if (st >= 63) return 0;
	if (ow || !g_useAtlas) return 2;
	if (ATLAS && st == 56){ atlasHits++; return AB::atlas56(me, you); }
	if (ER1 && st >= ERPN && st < 56 && (st >= jlo || st >= flo)){ const bool meB = !(st & 1); const u64 B = meB ? me : you, W = meB ? you : me;
		const int r = st < jlo || (!J1 && st >= flo) ? -1 : K2::judge1(B, W, meB ? wm : wy, meB ? wy : wm, ~occ, mv, st, QATT == 1);      // judge_side(deep = 1) と同じ値
#ifdef K2_CHECK
		if (st >= jlo) chkJ++; if (st >= jlo && r != erfast::judge_side(B, W, st + 1, QATT == 1)) chkJbad++; if (r >= 0) chkJhit++;
#endif
		if (r >= 0) return !r ? 0 : (QATT == 0) == meB ? 1 : -1;
		if (st >= flo){ const bool at = (QATT == 0) == meB; const int q = K1F::basic(you, me, wy, ~occ, mv, !meB, !at, FPLV); if (at ? q != 0 : q == 2) return at ? 0 : -1; } }
	else if (!ER1 && st >= ERULE && st < 56){ int w; if (erfast::judge_mover(me, you, st + 1, &w)) return w; }
	return 2; }
// term2 の後半(定理)だけ。前提: term2(…, 99, 99) が 2 を返した局面
static inline int theo2(u64 me, u64 you, u64 mv, u64 wm, u64 wy, int flo, int jlo){ if ((wy & mv) || !g_useAtlas) return 2; const u64 occ = me | you; const int st = __builtin_popcountll(occ);
	if (ER1 && st >= ERPN && st < 56 && (st >= jlo || st >= flo)){ const bool meB = !(st & 1); const u64 B = meB ? me : you, W = meB ? you : me; const int r = st < jlo || (!J1 && st >= flo) ? -1 : K2::judge1(B, W, meB ? wm : wy, meB ? wy : wm, ~occ, mv, st, QATT == 1); if (r >= 0) return !r ? 0 : (QATT == 0) == meB ? 1 : -1;
		if (st >= flo){ const bool at = (QATT == 0) == meB; const int q = K1F::basic(you, me, wy, ~occ, mv, !meB, !at, FPLV); if (at ? q != 0 : q == 2) return at ? 0 : -1; } }
	return 2; }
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
	if (g_useAtlas && ER1 && !oppwin && st >= ERPN && st < 56){ bool meB = !(st & 1); int r = erfast::judge_side(meB ? me : you, meB ? you : me, st + 1, QATT == 1); if (r >= 0) return !r ? 0 : (QATT == 0) == meB ? 1 : -1; }
	else if (g_useAtlas && !oppwin && st >= ERULE && st < 56){ int w; if (erfast::judge_mover(me, you, st + 1, &w)) return w; }
	return 2;
}

// ================= D4 正規化 =================
static thread_local uint16_t SYM[8][65536];
static void init_sym(){ K2::init(); K1F::init();
	for (int s = 0; s < 8; s++){
		int perm[16];
		for (int y = 0; y < 4; y++) for (int x = 0; x < 4; x++){
			int a = x, b = y; if (s & 4) swap(a, b); if (s & 1) a = 3 - a; if (s & 2) b = 3 - b;
			perm[x + 4 * y] = a + 4 * b; }
		for (int m = 0; m < 65536; m++){ int r = 0; for (int i = 0; i < 16; i++) if (m >> i & 1) r |= 1 << perm[i]; SYM[s][m] = r; }
	}
}
static inline u64 tf(int s, u64 b){ return (u64)SYM[s][b & 0xffff] | (u64)SYM[s][b >> 16 & 0xffff] << 16 | (u64)SYM[s][b >> 32 & 0xffff] << 32 | (u64)SYM[s][b >> 48] << 48; }
static thread_local bool NOCAN = false; static thread_local int NCMODE = 1;   // NOCAN = いまの根では正規化を省く(K6)。NCMODE = 0 なら省かない
static inline void canon(u64 me, u64 you, u64& a, u64& b){ if (NOCAN){ a = me; b = you; return; } K2::canon(me, you, a, b); }
// 根の石(黒 B・白 W)と、恒等以外の 7 つの対称で写した像が、どれも「同じマスで色が違う」所を持つか。
// 持つなら、この根より下の局面 P とその像 g(P) が、両方とも根の石を含むことは無い(含むなら P は R と g^-1(R) を含むが、その 2 つは色が食い違う)。だから正規化しなくても、同じとみなせる局面を見落とさない
static bool symBreaks(u64 B, u64 W){ for (int t = 1; t < 8; t++) if (!((tf(t, B) & W) | (tf(t, W) & B))) return false; return true; }
static inline void canon_ref(u64 me, u64 you, u64& a, u64& b){
	a = me; b = you;
	for (int s = 1; s < 8; s++){ u64 x = tf(s, me), y = tf(s, you); if (x < a || (x == a && y < b)){ a = x; b = y; } }
}

// ================= 証明書 C(F) の葉 =================
namespace CFL {
static thread_local int on = 0, from = 24, rmax = 24, lvl = 2, ae = 1; static thread_local long long climit = 20000;
static thread_local u64 calls = 0, hits = 0, cacheHits = 0; static thread_local double secs = 0;
struct CE { u64 b, w; int8_t v; }; static thread_local CE* cache = nullptr; static const int CBITS = 20;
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
static thread_local int dnec = 0; static thread_local u64 dnecCut = 0;
static thread_local int Don = 0, Dfrom = 24, Drmax = 20, Dlvl = 1, dpre = 0, lazy = 0, nec = 0; static thread_local long long Dlim = 5000;
static thread_local u64 dcalls = 0, dhits = 0, necCut = 0, dpreHits = 0; static thread_local double dsecs = 0;
struct DE { u64 b, w; int8_t v; }; static thread_local DE* dcache = nullptr; static const int DBITS = 20;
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
static thread_local int nm = 0, nmv = 2; static thread_local u64 nmHit = 0; static thread_local int la = 0; static thread_local u64 laEv = 0, laHit = 0, la2Hit = 0; static thread_local int on = 0; static thread_local long long BUD = 2000; static thread_local u64 calls = 0, hits = 0, nodesTot = 0, aborts = 0; static thread_local double secs = 0; static thread_local int timing = 0;
static thread_local long long bud; static thread_local bool ab;
struct TE { u64 me, you; }; static thread_local TE* tt = nullptr; static thread_local int TB = 20; // you の最上位ビットは使わないので、結果は別配列
static thread_local uint8_t* tv = nullptr;
static void init(){ if (getenv("P1_VCF")) on = atoi(getenv("P1_VCF")); if (getenv("P1_LA")) la = atoi(getenv("P1_LA")); if (getenv("P1_NMV")) nmv = atoi(getenv("P1_NMV")); if (getenv("P1_CFG")){ nm = atoi(getenv("P1_CFG")) & 3; if (nm & 2) la = 1; } if (getenv("P1_VCFBUD")) BUD = atoll(getenv("P1_VCFBUD")); if (getenv("P1_VCFTB")) TB = atoi(getenv("P1_VCFTB")); if (getenv("P1_VCFTIME")) timing = atoi(getenv("P1_VCFTIME"));
	if (on){ tt = (TE*)calloc(1ull << TB, sizeof(TE)); tv = (uint8_t*)calloc(1ull << TB, 1); } }   // K2: VC2 を使うので、この表は触らない(calloc だけなら実メモリは使わない)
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
// ======== ここから K6_証明数の理論/m_k6_ol.hpp(K6 の学習つき初期値) ========
// 証明数・反証数の初期値を「費用 ÷ 見込み」で付け、見込みと費用を葉の問題(根)ごとにその場で学ぶ(第 23 波 K6)。
// 決めるのは探索の順番だけ。0 と無限大(= 確定)は作らないので、答えの正しさには関係しない。
//
// 式: 証明数 = W + L·e^-t、反証数 = L + W·e^t(= 期待費用 ÷ 見込み)。W = UNITS·(C勝/C0)^GC、L = 同(C負)。t = 攻め側が勝つ見込みの対数オッズ、C勝・C負 = 攻め側の勝ち・負けのときに、その局面を片付ける費用(孫の判定 1 回 = 1、αβ 1 節点 = 0.24)。
//   t     = [定数, 石数, log k, 攻め側のまだ打てないリーチの数(2・3・4 段目), 守り側の同, 攻め側の生きた 2 連の数, 守り側の同] × 固定の係数(石数で変わる) + 切片 + Σ(根から増えた石の重み w[攻守][マス])
//   log C = [定数, 40 - 石数, log k] × 固定の係数(答え別) + 切片(答え別) + Σ(同 wc)      k = 未決の応手の数(先読みで数える)
//   固定の係数は標本 A2 の葉 2,783 個から当てた。切片と重みは、根ごとに 0 から始めて、αβ で答えが出た子で直す。
//
// 使い方(前提: 筋の表 LINES・CL・NCL が先にあること。df-pn に入れる所は次の 7 か所。見本 = port/m_k2_pn.hpp の「K6」の印):
//  1. prove の始めに OL6::start(攻め側の石, 守り側の石, 攻め側の色)。重みを 0 に戻す(CARRY > 0 なら、石の違いが CARRY 個以下の前の葉の重みを KAP 倍で引き継ぐ)。
//  2. 節点ごとに OL6::Par p = OL6::par(攻め側の石, 守り側の石, 子の手番が攻め側か, 子の石数)。OL6::ver が p.ver と違えば OL6::refresh(p)。
//  3. 子の先読みの前に OL6::Lf f = OL6::leaf(p, 打ったマス, 子の手番側のリーチ, 相手のリーチ, 子で打てるマス)(盤面だけで決まる部分)。
//  4. 先読みで k が決まったら f = OL6::atK(f, 子の手番が攻め側か, k)、値は OL6::val(p, f, 打ったマス, 1, pn, dn)。
//     親が選ぶ側の数(親が攻め番なら pn、守り番なら dn)は k について減らない。OL6::klim(p, f, マス, T, m) = その数が T 以下である最大の k(先読みの打ち切り用。atK の前の f を渡す)。
//  5. 表には、値の代わりに pn = OL6::pack(f)、dn = 1 と「まだ展開していない葉」の印を入れ、読んだら OL6::unpack → OL6::val で値に直す。重みが変わったら、まだ展開していない子の値を作り直す。
//  6. まだ展開していない子に αβ を当てて答えが出たら OL6::learn(攻め側の石, 守り側の石(子の盤面), 子の石数, 子の手番が攻め側か, f, 攻め側の勝ちか, 費用)。
//     学ぶのは αβ の答えだけ(内側の節点の答えは、早く解けた側に偏るので使わない)。
//  7. 親の和(攻め番の反証数、守り番の証明数)は、未決なら INF - 1 で頭打ちにする(値が大きいので、和が INF に届くと「確定」と取り違える)。しきい値を引くときは頭打ちの前の和を使い、子に渡すしきい値は子の今の値より必ず大きくする(でないと進まない)。




#ifdef OL6_PLANE

#endif
namespace OL6 {
typedef unsigned long long u64; typedef uint32_t u32;
static thread_local int ON = 1, UNITS = 16, CARRY = 0, SF = 1, CQ = 0, CW = 1; static thread_local double GC = 0.6, C0 = 50, ETA = 0.6, ETAC = 0.02, ETAB = 0.05, KAP = 0.5, GKEEP = 0.2, MS = 1, MC = 1, CK = 1, AK = 1, KG = 0.6;   // SF: 1 = 盤面の数 8 個の式(0 = 使わない、2 = plane の静的評価 z、3 = 両方。0・2・3 は比較用)
// 係数 [問い 0 = 黒が攻める、1 = 白が攻める][子の手番 0 = 守り側、1 = 攻め側][定数, x, log k, 盤面の数 8 個(攻めのリーチ 2・3・4 段目, 守りの同, 攻めの 2 連, 守りの 2 連), 同 × x]。x = (40 - 石数)/10。A4 は log k のあとに z, x·z が入る
static const double A3[2][2][19] = {{{-0.475, 0.284, -0.558, -0.083, 0.918, 0.691, 0.022, -0.333, -0.406, 0.136, -0.211, -0.240, 0.602, 0.099, -0.290, 0.167, -0.527, 0.353, -0.366}, {-0.330, 1.087, 0.571, 1.159, 1.392, 0.663, -1.151, -0.949, -0.907, 0.341, -0.265, -0.453, -0.529, -0.633, -0.678, -0.506, 0.098, 0.065, -0.252}}, {{-0.506, 0.558, -0.416, 0.554, 1.105, 0.375, 0.031, -0.255, -0.357, 0.129, -0.158, -0.342, 0.485, 0.586, -0.332, -1.186, -0.426, 0.493, -0.294}, {-0.073, -0.100, 0.647, -0.267, 1.197, 0.320, -0.427, -0.994, -0.534, 0.222, -0.261, -0.635, 0.074, 1.090, -0.303, -0.228, -0.356, 0.432, -0.144}}};
static const double A4[2][2][21] = {{{-0.307, 0.406, -0.618, 0.157, 0.178, -0.143, 0.547, 0.581, 0.268, -0.256, -0.308, 0.096, -0.153, -0.231, 0.226, 0.098, -0.240, 0.403, -0.437, 0.290, -0.297}, {-0.279, 0.876, 0.596, 0.181, 0.098, 1.034, 1.015, 0.528, -0.876, -0.760, -0.809, 0.275, -0.220, -0.380, -0.758, -0.677, -0.597, -0.367, 0.289, 0.000, -0.218}}, {{-0.704, 0.483, -0.444, 0.271, 0.561, 0.127, 0.695, 0.187, 0.268, 0.363, -0.230, 0.050, -0.075, -0.757, -0.142, 0.101, -0.068, -0.446, -0.153, 0.342, -0.222}, {-0.199, -0.150, 0.650, 0.156, 0.405, -0.537, 0.811, 0.212, -0.195, -0.647, -0.542, 0.168, -0.218, -0.953, -0.052, 0.858, -0.210, 0.209, -0.241, 0.325, -0.197}}};   // z つき(OL6_PLANE のときだけ)
static const double A1[2][2][4] = {{{0.254, 0.019, -0.632, 0.377}, {-1.385, 0.012, 0.773, 0.592}}, {{-0.104, 0.068, -0.437, 0.560}, {-1.708, 0.126, 0.605, 0.535}}}, A0[2][2][3] = {{{0.044, 0.033, -0.445}, {-0.920, 0.094, 0.539}}, {{0.430, 0.096, -0.420}, {-0.313, 0.107, 0.569}}};
static const double Q1[2][2][4] = {{{5.155, 0.417, 0.604, 0.123}, {5.238, 0.480, 0.610, -0.123}}, {{5.524, 0.372, 0.971, 0.120}, {7.176, 0.340, 0.320, -0.133}}}, Q2[2][2][3] = {{{4.720, 0.455, 0.367}, {5.219, 0.326, 0.455}}, {{4.043, 0.340, 0.987}, {5.402, 0.219, 0.535}}};
// 答え別の費用 [問い][子の手番][攻め側の負け・勝ち][定数, 40 - 石数, log k]。全部の応手を片付けないといけない側では k のほぼ 1 乗、1 つで足りる側では 0.15〜0.5 乗
static const double Q3[2][2][2][3] = {{{{5.135, 0.402, 0.149}, {4.142, 0.434, 0.896}}, {{4.347, 0.417, 1.015}, {5.485, 0.270, 0.301}}}, {{{5.057, 0.324, 0.434}, {3.704, 0.258, 1.369}}, {{4.789, 0.324, 1.161}, {5.301, 0.187, 0.485}}}};
static const int16_t* tab[2] = {nullptr, nullptr}; static thread_local int ATT = 0; static thread_local u32 ver = 1; static thread_local u64 rootOcc = 0, rA = 0, rD = 0, nLearn = 0; static thread_local int rAtt = -1; static thread_local bool rdy = false;
static thread_local float w[2][64], g[2][64], b[4], gb[4], wc[2][64], bc[4], bo[2][4], PK[2][2][2][17], LK[17], PT[2][2][17], PC[2][2][17], a_[2][2][3], q_[2][2][4], co[2][2][65][9];   // co[問い][手番][石数] = 盤面の数 8 個と z の係数(石数で決まる)。   // PT = e^{-a·log k}、PC = e^{GC·c·log k}
static thread_local double llS = 0, llO = 0;   // 計測用: 固定の式だけの見込み・学習後の見込みの、対数損失の和
static void prep(){ for (int q = 0; q < 2; q++) for (int c = 0; c < 2; c++){ for (int i = 0; i < 3; i++) a_[q][c][i] = (float)((SF == 1 ? A3[q][c][i] : SF == 3 ? A4[q][c][i] : SF == 2 ? A1[q][c][i] : A0[q][c][i]) * (i == 1 && (SF == 1 || SF == 3) ? 0.1 : 1));
		for (int st = 0; st < 65; st++){ const double x = (40 - st) * 0.1; for (int i = 0; i < 8; i++) co[q][c][st][i] = (float)(SF == 1 ? A3[q][c][3 + i] + x * A3[q][c][11 + i] : SF == 3 ? A4[q][c][5 + i] + x * A4[q][c][13 + i] : 0); co[q][c][st][8] = (float)(SF == 2 ? A1[q][c][3] : SF == 3 ? A4[q][c][3] + x * A4[q][c][4] : 0); }
		 for (int i = 0; i < 4; i++) q_[q][c][i] = (float)(i == 3 ? (SF >= 2 ? Q1[q][c][3] : 0) : (CQ ? Q2[q][c][i] : Q1[q][c][i]) * (i == 2 ? CK : 1)); a_[q][c][2] *= (float)AK; }
	for (int k = 1; k <= 16; k++){ LK[k] = (float)log((double)k); for (int q = 0; q < 2; q++) for (int c = 0; c < 2; c++){ PT[q][c][k] = (float)exp(-a_[q][c][2] * LK[k]); PC[q][c][k] = (float)exp(GC * q_[q][c][2] * LK[k]); for (int y = 0; y < 2; y++) PK[q][c][y][k] = (float)exp(KG * Q3[q][c][y][2] * LK[k]); } } rdy = true; }
static void reset(u64 occ){ rootOcc = occ; for (int s = 0; s < 2; s++) for (int i = 0; i < 64; i++){ w[s][i] = wc[s][i] = 0; g[s][i] = 1; } for (int i = 0; i < 4; i++){ b[i] = bc[i] = bo[0][i] = bo[1][i] = 0; gb[i] = 1; } }
static void start(u64 A, u64 D, int att){ if (!rdy) prep(); const u64 occ = A | D; ver++; nLearn = 0; llS = llO = 0;
	if (CARRY && rAtt == att && __builtin_popcountll(A ^ rA) + __builtin_popcountll(D ^ rD) <= CARRY){ float db = 0, dc = 0;   // 前の葉の重みを引き継ぐ。新しい根に最初からある石の分は切片へ移す
		for (int s = 0; s < 2; s++) for (u64 t = (s ? D : A) & ~rootOcc; t; t &= t - 1){ const int i = __builtin_ctzll(t); db += w[s][i]; dc += wc[s][i]; }
		for (int j = 0; j < 4; j++){ b[j] = (float)((b[j] + (j < 2 ? db : 0)) * KAP); bc[j] = (float)((bc[j] + (j < 2 ? dc : 0)) * KAP); gb[j] = (float)(1 + GKEEP * (gb[j] - 1)); for (int y = 0; y < 2; y++) bo[y][j] = (float)((bo[y][j] + (j < 2 ? dc : 0)) * KAP); }
		for (int s = 0; s < 2; s++) for (int i = 0; i < 64; i++){ if (occ >> i & 1) w[s][i] = wc[s][i] = 0; w[s][i] *= (float)KAP; wc[s][i] *= (float)KAP; g[s][i] = (float)(1 + GKEEP * (g[s][i] - 1)); } rootOcc = occ; }
	else reset(occ);
	ATT = att; rA = A; rD = D; rAtt = att; }
struct Par { float t, c, co[2]; u32 ver; int st, sd, n2[2]; u64 A, D; bool cAtt; };   // 親の節点ごと: 子に共通の部分。sd = 子で増える石の側(0 = 攻め側)、n2 = 親の盤面の生きた 2 連の数(初めて要るときに数える)
struct Lf { float t, c; };                                                       // 子の盤面だけで決まる部分(atK を通すと k の分も入る)
static inline void refresh(Par& p){ float s = 0, c = 0; for (u64 m = p.A & ~rootOcc; m; m &= m - 1){ const int i = __builtin_ctzll(m); s += w[0][i]; c += wc[0][i]; } for (u64 m = p.D & ~rootOcc; m; m &= m - 1){ const int i = __builtin_ctzll(m); s += w[1][i]; c += wc[1][i]; }
	const float x = (36 - p.st) * 0.125f; p.t = (float)MS * s + b[p.cAtt] + b[2 + p.cAtt] * x; p.c = (float)MC * c + bc[p.cAtt] + bc[2 + p.cAtt] * x; if (CW) for (int y = 0; y < 2; y++){ const double* q = Q3[ATT][p.cAtt][y]; p.co[y] = (float)UNITS * expf((float)GC * ((float)MC * c + bo[y][p.cAtt] + bo[y][2 + p.cAtt] * x + (float)(q[0] + q[1] * (40 - p.st) - log(C0)))); } p.ver = ver; }
static inline Par par(u64 A, u64 D, bool cAtt, int st){ Par p; p.A = A; p.D = D; p.cAtt = cAtt; p.sd = cAtt ? 1 : 0; p.st = st; p.n2[0] = -1; refresh(p); return p; }
static inline Lf leaf(Par& p, int cell, u64 X, u64 Y, u64 mv){ const float *a = a_[ATT][p.cAtt], *q = q_[ATT][p.cAtt], *u = co[ATT][p.cAtt][p.st]; Lf f; f.t = a[0] + a[1] * (40 - p.st); f.c = CW ? 0 : q[0] + q[1] * (40 - p.st);
	auto pc = [](u64 x){ return __builtin_popcountll(x); };
	if (SF & 1){ const u64 TA = (p.cAtt ? X : Y) & ~mv, TD = (p.cAtt ? Y : X) & ~mv; for (int z = 1; z < 4; z++) f.t += u[z - 1] * pc(TA >> 16 * z & 0xffff) + u[2 + z] * pc(TD >> 16 * z & 0xffff);
		if (p.n2[0] < 0){ int x = 0, y = 0; for (int l = 0; l < 76; l++){ const int m = pc(p.A & LINES[l]), n = pc(p.D & LINES[l]); x += m == 2 && !n; y += n == 2 && !m; } p.n2[0] = x; p.n2[1] = y; }
		const u64 M = p.sd ? p.D : p.A, O = p.sd ? p.A : p.D; int n[2] = {p.n2[0], p.n2[1]}; for (int i = 0; i < NCL[cell]; i++){ const int m = pc(M & CL[cell][i]), o = pc(O & CL[cell][i]); if (!o) n[p.sd] += (m == 1) - (m == 2); if (!m && o == 2) n[!p.sd]--; } f.t += u[6] * n[0] + u[7] * n[1]; }
#ifdef OL6_PLANE
	if (SF >= 2){ const u64 b1 = 1ull << cell, A = p.A | (p.sd ? 0 : b1), D = p.D | (p.sd ? b1 : 0); float z = plane_feat::term(p.cAtt ? A : D, p.cAtt ? D : A, tab[p.st & 1]) / 256.0f; if (!p.cAtt) z = -z; f.t += u[8] * z; f.c += q[3] * z; }
#endif
	return f; }
static inline u32 clampv(float x){ return x >= 1 ? (x < 2e7f ? (u32)x : 20000000u) : 1u; }   // NaN は 1 にする(0 = 確定 にしない)
static inline void val(const Par& p, const Lf& f, int cell, int k, u32& pn, u32& dn){ if (k > 16) k = 16;
	if (CW){ const float q = expf(-(f.t + p.t + (float)MS * w[p.sd][cell])) * PT[ATT][p.cAtt][k], m = expf((float)(GC * MC) * wc[p.sd][cell]), W = m * p.co[1] * PK[ATT][p.cAtt][1][k] * (f.c > 0 ? expf((float)(KG * Q3[ATT][p.cAtt][1][2]) * f.c) : 1), L = m * p.co[0] * PK[ATT][p.cAtt][0][k] * (f.c > 0 ? expf((float)(KG * Q3[ATT][p.cAtt][0][2]) * f.c) : 1); pn = clampv(W + L * q); dn = clampv(L + W / q); return; }   // f.c = log k
	const float q = expf(-(f.t + p.t + (float)MS * w[p.sd][cell])) * PT[ATT][p.cAtt][k], B = (float)UNITS * expf((float)GC * (f.c + p.c + (float)MC * wc[p.sd][cell] - (float)log(C0))) * PC[ATT][p.cAtt][k]; pn = clampv(B * (1 + q)); dn = clampv(B * (1 + 1 / q)); }
static inline int klim(const Par& p, const Lf& f, int cell, double T, int m){ if (m > 16) m = 16;
	if (CW){ const float e = f.t + p.t + (float)MS * w[p.sd][cell], q = expf(p.cAtt ? e : -e), z = expf((float)(GC * MC) * wc[p.sd][cell]), W = z * p.co[1], L = z * p.co[0]; const float *PW = PK[ATT][p.cAtt][1], *PL = PK[ATT][p.cAtt][0], *P = PT[ATT][p.cAtt]; int k = 0; while (k < m && (p.cAtt ? L * PL[k + 1] + W * PW[k + 1] * q / P[k + 1] : W * PW[k + 1] + L * PL[k + 1] * q * P[k + 1]) <= T) k++; return k; }
	const float e = f.t + p.t + (float)MS * w[p.sd][cell], q = expf(p.cAtt ? e : -e), B = (float)UNITS * expf((float)GC * (f.c + p.c + (float)MC * wc[p.sd][cell] - (float)log(C0))); int k = 0; while (k < m && B * PC[ATT][p.cAtt][k + 1] * (1 + (p.cAtt ? q / PT[ATT][1][k + 1] : q * PT[ATT][0][k + 1])) <= T) k++; return k; }
static inline u32 sel(const Par& p, const Lf& f, int cell, int k){ u32 pn, dn; val(p, f, cell, k, pn, dn); return p.cAtt ? dn : pn; }   // 親が選ぶ側の数
static inline Lf atK(const Lf& f, bool cAtt, int k){ if (k > 16) k = 16; Lf r; r.t = f.t + a_[ATT][cAtt][2] * LK[k]; r.c = f.c + (CW ? 1 : q_[ATT][cAtt][2]) * LK[k]; return r; }
static inline u32 pack(const Lf& f){ const int t = (int)((std::max(-31.9f, std::min(31.9f, f.t)) + 32) * 1024), c = (int)((std::max(-3.9f, std::min(27.9f, f.c)) + 4) * 2048); return (u32)t << 16 | (u32)c; }   // 16 ビットずつ(0 にはならない)
static inline Lf unpack(u32 x){ Lf f; f.t = (x >> 16) / 1024.0f - 32; f.c = (x & 0xffff) / 2048.0f - 4; return f; }
static void learn(u64 A, u64 D, int st, bool cAtt, const Lf& f, bool win, double cost){ const float x = (36 - st) * 0.125f; float* B = CW ? bo[win] : bc; float s = b[cAtt] + b[2 + cAtt] * x, c = B[cAtt] + B[2 + cAtt] * x; int id[2][48], n[2] = {0, 0};
	for (int sd = 0; sd < 2; sd++) for (u64 m = (sd ? D : A) & ~rootOcc; m && n[sd] < 48; m &= m - 1){ const int i = __builtin_ctzll(m); id[sd][n[sd]++] = i; s += w[sd][i]; c += wc[sd][i]; }
	const float p = 1 / (1 + expf(-(f.t + s))), e = (win ? 1.0f : 0.0f) - p, e2 = e * e, r = (float)log(std::max(1.0, cost)) - ((CW ? (float)(Q3[ATT][cAtt][win][0] + Q3[ATT][cAtt][win][1] * (40 - st)) + (float)Q3[ATT][cAtt][win][2] * f.c : f.c) + c); nLearn++; { const double q = 1 / (1 + exp(-f.t)); llS -= log(std::max(1e-6, win ? q : 1 - q)); llO -= log(std::max(1e-6, win ? (double)p : 1 - (double)p)); }
	const float eta = (float)ETA, ec = (float)ETAC * r, eb = (float)ETAB * r; gb[cAtt] += e2; b[cAtt] += eta * e / sqrtf(gb[cAtt]); gb[2 + cAtt] += e2 * x * x; b[2 + cAtt] += eta * e * x / sqrtf(gb[2 + cAtt]); B[cAtt] += eb; B[2 + cAtt] += eb * x;
	for (int sd = 0; sd < 2; sd++) for (int j = 0; j < n[sd]; j++){ const int i = id[sd][j]; g[sd][i] += e2; w[sd][i] += eta * e / sqrtf(g[sd][i]); wc[sd][i] += ec; } ver++; }
static bool cfg(const char* k, double v){ struct { const char* n; double* p; } D[] = {{"gc", &GC}, {"oc0", &C0}, {"eta", &ETA}, {"etac", &ETAC}, {"etab", &ETAB}, {"kap", &KAP}, {"gkeep", &GKEEP}, {"ms", &MS}, {"mc", &MC}, {"ck", &CK}, {"ak", &AK}, {"kg", &KG}}; for (auto& d : D) if (!strcmp(k, d.n)){ *d.p = v; rdy = false; return true; } struct { const char* n; int* p; } I[] = {{"ol", &ON}, {"carry", &CARRY}, {"ou", &UNITS}, {"sf", &SF}, {"cq", &CQ}, {"cw", &CW}}; for (auto& d : I) if (!strcmp(k, d.n)){ *d.p = (int)v; rdy = false; return true; } return false; }
}
// ======== ここまで K6_証明数の理論/m_k6_ol.hpp(K6 の学習つき初期値) ========
// ======== ここから m_k2_vcf.hpp ========
// 連続リーチの探索(VC::rec・VC::win)の速い版(第 23 波 K2)。打ち切りが起きない限り、もとの VC::win と同じ値を返す。
// 違い: (1) リーチを呼び出し側から受け取る。(2) 「すぐ置ける勝ちマス」を作る手だけを、ビット並列で先に選ぶ(K2::threatMoves)。1 つも無ければ表も引かずに終わる。
//       (3) 二重リーチになる手を先に探す。(4) 表は 1 件 8 バイト(鍵は m_k2_ab.hpp と同じ方式で、盤面全体を正確に照合)。
namespace VC2 {
typedef unsigned long long u64;
static thread_local long long BUD = 2000, bud = 0; static thread_local bool ab = false; static thread_local u64 calls = 0, hits = 0, aborts = 0, nodesTot = 0, quick = 0;
#ifndef VC2BB
#define VC2BB 16
#endif
static const int BB = VC2BB; static thread_local u64 *TT = nullptr, *TTP = nullptr, *CUR = nullptr;   // TTP = 「相手が 1 手パスした局面」用の表(石の数の条件が違い、同じ表に入れると鍵の最下位ビットを省けないので分ける)。CUR = いま使っている表
#ifdef K2_ABST
static thread_local u64 vS[5], vN[5], vC[16], vD[16];
#endif
static thread_local u64 callsP = 0, hitsP = 0, abP = 0; static thread_local long long BUDP = 300;
//                                 // 2^16 行 × 2 件 × 8 バイト = 1 MB
static void init(){ if (TT) return; TT = (u64*)_mm_malloc(16ull << BB, 64); memset(TT, 0, 16ull << BB); TTP = (u64*)_mm_malloc(16ull << BB, 64); memset(TTP, 0, 16ull << BB); CUR = TT; }
static void clear(){ memset(TT, 0, 16ull << BB); memset(TTP, 0, 16ull << BB); }
static inline u64* slot(u64 me, u64 occ, u64 mv, u64& key){ const u64 A = (me | mv) >> 1, F = occ >> 48, r = A >> BB | F << (63 - BB); u64 x = r * 0x9E3779B97F4A7C15ull; x ^= x >> 32; x *= 0xD6E8FEB86659FD93ull; key = r << 1; return CUR + (((A ^ x >> (64 - BB)) & ((1ull << BB) - 1)) << 1); }
// 前提: wm・wy = 双方のリーチ(空きマスだけ)、wm & mv = 0(手番側 me に即勝ちが無い)
static bool rec(u64 me, u64 you, u64 mv, u64 wm, u64 wy){
	const u64 ow = wy & mv; if (ow & (ow - 1)) return false;
	u64 cand = (ow ? ow : mv) & ~(wy >> 16); if (!cand) return false; cand &= K2::threatMoves(me, mv, wm); if (!cand) return false;
	u64 key; u64* e = slot(me, me | you, mv, key);
	if ((e[0] & ~1ull) == key && e[0]) return e[0] & 1; if ((e[1] & ~1ull) == key && e[1]){ const u64 t = e[1]; e[1] = e[0]; e[0] = t; return t & 1; }
	if (--bud < 0){ ab = true; return false; }
	nodesTot++; bool res = false; u64 cc[16], cw[16]; int n = 0;
	for (u64 t = cand; t; t &= t - 1){ const int c = __builtin_ctzll(t); const u64 b = 1ull << c, w2 = wm | K2::reachAdd(me | b, you, c), th = w2 & ((mv ^ b) | b << 16); if (th & (th - 1)){ res = true; break; } cc[n] = b; cw[n++] = w2; }
	if (!res) for (int i = 0; i < n; i++){ const u64 b = cc[i], m2 = me | b, mv2 = (mv ^ b) | b << 16, th = cw[i] & mv2, y2 = you | th, mv3 = (mv2 ^ th) | th << 16, w3 = cw[i] & ~th;
		if (w3 & mv3){ res = true; break; }                                                 // 受けた石の真上が勝ちマス
		if (rec(m2, y2, mv3, w3, ((wy & ~b) | K2::reachAdd(y2, m2, __builtin_ctzll(th))) & ~th)){ res = true; break; }
		if (ab) return false; }
	e[1] = e[0]; e[0] = key | (u64)res;
	return res; }
// 手番側 me に連続リーチの勝ちがあるか。wm・wy はリーチ(空きマスだけ)
#ifdef K2_VCDUMP
static void dump(u64 me, u64 you){ static FILE* f = nullptr; static thread_local u64 n = 0, skip = getenv("VCSKIP") ? strtoull(getenv("VCSKIP"), 0, 10) : 0, lim = getenv("VCN") ? strtoull(getenv("VCN"), 0, 10) : 3000000; if (n++ < skip || n > skip + lim) return; if (!f) f = fopen("out/vccalls.bin", "wb"); u64 x[2] = {me, you}; fwrite(x, 16, 1, f); if (n == skip + lim){ fclose(f); f = nullptr; } }
#endif
static inline bool win(u64 me, u64 you, u64 mv, u64 wm, u64 wy){ calls++;
#ifdef K2_VCDUMP
	dump(me, you);
#endif
 if (wm & mv){ hits++; return true; } bud = BUD; ab = false;
#ifdef K2_ABST
	{ const u64 n0 = nodesTot; const u64 ow = wy & mv; u64 cd = 0; if (!(ow & (ow - 1))) cd = (ow ? ow : mv) & ~(wy >> 16) & K2::threatMoves(me, mv, wm); const bool r = rec(me, you, mv, wm, wy); const u64 d = nodesTot - n0; const int k = !cd ? 0 : !d ? (r ? 1 : 2) : r ? 3 : 4; vS[k]++; vN[k] += d; vC[min(15, __builtin_popcountll(cd))]++; if (d) vD[min(15, (int)d)]++; if (r) hits++; if (ab) aborts++; return r; }
#endif
	const bool r = rec(me, you, mv, wm, wy); if (r) hits++; if (ab) aborts++; return r; }
// 相手(実際の手番側)が 1 手パスしたとして、me に連続リーチの勝ちがあるか。前提は win と同じ(wm & mv = 0)。戻り値 1 = ある、0 = 無い、-1 = 予算切れで分からない
static inline int winP(u64 me, u64 you, u64 mv, u64 wm, u64 wy){ callsP++; if (!K2::threatMoves(me, mv, wm)) return 0; CUR = TTP; bud = BUDP; ab = false; const bool r = rec(me, you, mv, wm, wy); CUR = TT; if (ab){ ab = false; abP++; return -1; } if (r) hitsP++; return r; }
} // namespace VC2
// ======== ここまで m_k2_vcf.hpp ========
static inline bool vcwin(u64 me, u64 you, u64 mv, u64 wm, u64 wy){ const bool r = VC2::win(me, you, mv, wm, wy);
#ifdef K2_CHECK
	{ const u64 a0 = VC::aborts; const bool q = VC::win(me, you); if (VC2::ab || VC::aborts != a0) chkVab++; else { chkV++; if (q != r) chkVbad++; } }
#endif
	return r; }
namespace VT {
static thread_local int on = 0, L = 2; static thread_local long long K = 16, BUD = 300; static thread_local u64 calls = 0, hits = 0, nodesTot = 0; static thread_local double secs = 0;
static thread_local long long bud; static thread_local bool ab;
struct TE { u64 me, you; int8_t v; }; static thread_local TE* tt = nullptr; static const int TB = 18; // v: 0 無し, 1 勝ち, -(d+1) = 深さ d まで調べて見つからず(打ち切りなし)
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
static thread_local u64* mark = nullptr; static const int MB = 20;
static bool tried(u64 a, u64 b, int att, int lvl){ if (!mark) mark = (u64*)calloc(1u << MB, sizeof(u64)); u64 h = a * 0x9E3779B97F4A7C15ull ^ b * 0xC2B2AE3D27D4EB4Full ^ (u64)(att * 8 + lvl + 1) * 0xD6E8FEB86659FD93ull; h ^= h >> 31; u64 k = h | 1; u64& m = mark[(h >> 7) & ((1u << MB) - 1)]; if (m == k) return true; m = k; return false; }
}
// ================= df-pn =================
#ifndef K2_OVER
#define K2_OVER() (chrono::steady_clock::now() > deadline)
#endif
namespace PN {
static const u32 INF = 0x3fffffff;
struct E { u64 a, b; u32 pn, dn; u32 work; u32 att; };
static thread_local int TTBITS = 23; static thread_local E* TT; static thread_local u64 mask; static thread_local int AB2BITS = 16;   // K2: αβ の表は 2^AB2BITS 行 × 64 バイト(16 で 4 MB)
static thread_local u64 nodes, evals, abnodes, nodeLimit; static thread_local bool aborted; static thread_local int LEAFAB = 99; static thread_local int INITMODE = 0; static thread_local bool STORELEAF = true; static thread_local u64 ABBUD = 5000, abSolved = 0;
static thread_local int ATT; // 攻め側の色 0=黒 1=白
static thread_local chrono::steady_clock::time_point deadline = chrono::steady_clock::time_point::max(); static thread_local bool timeout = false;
static inline u64 hsh(u64 a, u64 b){ u64 h = a * 0x9E3779B97F4A7C15ull ^ (b + 0xC2B2AE3D27D4EB4Full) * 0xFF51AFD7ED558CCDull; h ^= h >> 32; h *= 0xD6E8FEB86659FD93ull; return h ^ h >> 32; } // 攻め側は含めない(同じバケットに両方の問いが入り、相互利用できる)
static thread_local u64 crossHits; static thread_local int DLZ = 0, ABLZ = 0; static thread_local u64 abCalls = 0; static thread_local double abSecs = 0;
// 同じ攻め側の値、無ければ「もう一方の攻め側が勝ち(証明済)」→ こちらは反証済、を返す
static bool lookup(u64 a, u64 b, u32& pn, u32& dn){
	E* bk = TT + ((hsh(a, b) & mask) & ~3ull); bool cross = false;
	for (int i = 0; i < 4; i++) if (bk[i].a == a && bk[i].b == b && (bk[i].pn | bk[i].dn)){
		if ((int)(bk[i].att & 1) == ATT){ pn = bk[i].pn; dn = bk[i].dn; return true; }
		if (bk[i].pn == 0) cross = true; }
	if (cross){ pn = INF; dn = 0; crossHits++; return true; }
	return false;
}
static void store(u64 a, u64 b, u32 pn, u32 dn, u32 work, bool leaf = false){   // leaf = まだ展開していない葉(pn に OL6::pack の値、dn = 1。att の 1〜5 ビットを 1 にして印にする)
	E* bk = TT + ((hsh(a, b) & mask) & ~3ull); E* r = nullptr;
	for (int i = 0; i < 4; i++) if (bk[i].a == a && bk[i].b == b && (int)(bk[i].att & 1) == ATT){ r = bk + i; break; }
	if (!r){ r = bk; for (int i = 1; i < 4; i++){
		bool pr = bk[i].pn == 0 || bk[i].dn == 0, prr = r->pn == 0 || r->dn == 0; // 解けた局面を少し優先して残す
		u64 wi = (u64)bk[i].work * (pr ? 4 : 1), wr = (u64)r->work * (prr ? 4 : 1);
		if (wi < wr) r = bk + i; } }
	r->a = a; r->b = b; r->att = ATT | (leaf ? 62u : 0); r->pn = pn; r->dn = dn; r->work = work;
}
static inline u32 sat(u64 x){ return x >= INF ? INF : (u32)x; }
static u32 workOf(u64 a, u64 b){ E* bk = TT + ((hsh(a, b) & mask) & ~3ull); for (int i = 0; i < 4; i++) if (bk[i].a == a && bk[i].b == b && (int)(bk[i].att & 1) == ATT) return bk[i].work; return 0; }
// 遅延判定を 1 局面・1 攻め側につき 1 回にするための印
static thread_local u64* lazyMark = nullptr; static const int LMBITS = 20;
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
	if ((nodes & 15) == 0 && K2_OVER()){ aborted = true; timeout = true; }
	if (DLZ){ int lv = LEAF::eval(me, you, ATT); // P1: 遅らせた D(F)(キャッシュがあるので再訪は安い)
		if (lv != 2){ bool aw = isOR ? (lv == 1) : (lv == -1); if (aw){ opn = 0; odn = INF; } else { opn = INF; odn = 0; } return 1; } }
	if (ABLZ && __builtin_popcountll(me | you) >= LEAFAB){ u64 qa, qb; canon(me, you, qa, qb);
		if (!VT::tried(qa, qb, ATT, 7)){ auto abt0 = chrono::steady_clock::now(); abCalls++;
#if K2_NEWAB
			if (!AB2::TT) AB2::init(AB2BITS); AB2::attW = ATT == 1; u64 n0 = AB2::nodes; AB2::nodeLimit = n0 + ABBUD; const bool aw2 = AB2::solve(me, you, isOR); bool done = !AB2::aborted; const int r = aw2 == isOR ? 1 : -1; abnodes += AB2::nodes - n0;
#else
			u64 n0 = AB::nodes; AB::nodeLimit = n0 + ABBUD; AB::aborted = false; bool sv = AB::useAtlas; AB::useAtlas = ATLAS != nullptr;
			int r = isOR ? AB::solve(me, you, 0, 1) : AB::solve(me, you, -1, 0); bool done = !AB::aborted;
			AB::useAtlas = sv; abnodes += AB::nodes - n0;
#endif
			abSecs += chrono::duration<double>(chrono::steady_clock::now() - abt0).count();
			if (done){ abSolved++; bool aw = isOR ? (r >= 1) : (r <= -1); if (aw){ opn = 0; odn = INF; } else { opn = INF; odn = 0; } return 1; } } }

	if (VT::on && (isOR ? (VT::on & 1) : (VT::on & 2))){ // P1: 手番側の VCT(仕事量に応じて段階的に)
		u64 va, vb; canon(me, you, va, vb); u32 w = workOf(va, vb); long long th = VT::K, bd = VT::BUD;
		for (int lv = 0; lv < VT::L; lv++, th *= 8, bd *= 8){ if ((long long)w < th) break; if (VT::tried(va, vb, ATT, lv)) continue;
			if (VT::win(me, you, 1 + lv, bd)){ if (isOR){ opn = 0; odn = INF; } else { opn = INF; odn = 0; } return 1; } } }

	int n = 0; u64 ca[16], cb[16], cme[16], cyou[16];
	u32 cpn[16], cdn[16]; u64 cok[16]; int cv[16];
	int ord[16], osc[16], no = 0;
	for (u64 t = ok; t; t &= t - 1){ int c = __builtin_ctzll(t); int sc = K2::score(me, you, c); int j = no++; while (j && osc[j-1] < sc){ ord[j] = ord[j-1]; osc[j] = osc[j-1]; j--; } ord[j] = c; osc[j] = sc; }
	const u64 occP = me | you, empP = ~occP, mvP = (occP << 16 | 0xffffull) & empP, rmP = Board::reach(me) & empP, ryP = Board::reach(you) & empP;   // K2: 親のリーチ。子と孫のリーチは差分で作る
	for (int oi = 0; oi < no; oi++){ canon(you, me | 1ull << ord[oi], ca[oi], cb[oi]); const char* p = (const char*)(TT + ((hsh(ca[oi], cb[oi]) & mask) & ~3ull)); __builtin_prefetch(p); __builtin_prefetch(p + 64); }   // K2: 子の行を先に呼んでおく
	for (int oi = 0; oi < no; oi++){ int c = ord[oi];
		cme[n] = you; cyou[n] = me | 1ull << c;
		cok[n] = 0; cv[n] = 9; // 9 = 未計算(置換表に値がある子は term を遅らせる)
		if (lookup(ca[n], cb[n], cpn[n], cdn[n])){}
		else { const u64 cb1 = 1ull << c, cmv = (mvP ^ cb1) | cb1 << 16, wX = ryP & ~cb1, wY = (rmP | K2::reachAdd(cyou[n], you, c)) & ~cb1;   // 子: 手番側 X = you、相手 Y = me + c
			cv[n] = term2(cme[n], cyou[n], cmv, wX, wY, cok[n]); evals++;
			if (cv[n] == 2 && VC::on && ((VC::on & 1) || isOR) && ((VC::on & 2) || !isOR) && vcwin(cme[n], cyou[n], cmv, wX, wY)) cv[n] = 1; // P1: 子の手番側に VCF(bit0: 攻め側が手番の子、bit1: 守り側が手番の子)
			int lak = -1;
			int nmv = 0; if (cv[n] == 2 && VC::nm && VC::win(cyou[n], cme[n])){ nmv = 1; VC::nmHit++; }
			if (cv[n] == 2 && VC::la && (!(VC::nm & 2) || nmv)){ // P1: 子の 1 手先読み。子の手番側 = cme[n]。子の手番側が攻め側なのは !isOR のとき
				bool cAtt = !isOR; int k = 0; bool good = false;
				for (u64 t2 = cok[n]; t2; t2 &= t2 - 1){ int c2 = __builtin_ctzll(t2); const u64 gb = 1ull << c2; u64 gm = cyou[n], gy = cme[n] | gb, gok = 0; const u64 gmv = (cmv ^ gb) | gb << 16, wGm = wY & ~gb, wGy = (wX | K2::reachAdd(gy, gm, c2)) & ~gb;
					int gv = term2(gm, gy, gmv, wGm, wGy, gok); VC::laEv++;
					if (gv == 2 && vcwin(gm, gy, gmv, wGm, wGy)) gv = 1;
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
// ======== ここから m_k2_pn2.hpp ========
// c_t_y48.hpp の namespace PN の中に読み込む。本番の設定だけの df-pn の節点(合成 v2。第 23 波 K2)。
// mid と同じ約束: (me, you) は未終端(ok は空でない)、しきい値を超えるまで展開して (opn, odn) と仕事量を返す。もとの mid との違い(答えは変わらない。木は変わる):
//  1. LEAFAB 石以上は、理由つきの表を持つ αβ(AB2W。WHYAB = 0 なら AB2)で厳密に解く。
//  2. 子は、(a) 置換表 → (b) 終端判定と定理 → (c) 子の手番側の連続リーチと 1 手先読み の順に調べ、手番側の目的が達せられる子が見つかった時点で終わる。
//  3. 1 手先読みは「競走」にする: 兄弟で応手の順番を共有し(前の兄弟で決め手になった手 → 前の兄弟で助かった手 → 残り)、いちばん良い兄弟に負けると分かった子は、数え終わる前にやめて比例で見積もる。
//     値を 0・無限大(= 確定)にするのは、応手 1 つで決まったときか、全部の応手を調べて全部駄目だったときだけ。
//  4. まだ展開していない子の値(証明数・反証数)は、その場で学ぶ式(OL6、K6)で付ける。OL6::ON = 0 なら 未決の応手の数。
// ---- 設定 ----
static thread_local int WHYAB = 1;                                   // αβ: 1 = 理由つきの表(AB2W)、0 = AB2
static thread_local int FCLO = 28, FGLO = 28;                        // 子・孫に K1 の F‴ を当て始める石数(これより少ない石数では、当たりがほとんど無い)
static thread_local int CFN = 0;                                     // 1: 子に当てる F‴ は根のときだけ
static thread_local int LMUL = 1, LADD = 1;                          // 競走の打ち切り(OL6 を使わないとき): 未決の応手が「いちばん良い兄弟 × LMUL + LADD」を超えたら
static thread_local double RM = 1, RA = 0;                           // 同(OL6 を使うとき): 値が「いちばん良い兄弟 × RM + RA」を超えたら
static thread_local int RORD = 1;                                    // OL6 を使うとき、見込みの良い子から先に調べる
static thread_local double SKK = 0.6;                                // RORD の見込みで仮に置く、未決の応手の数 = 着手の数 × SKK
static thread_local int PASS = 0;                                    // 1: 子で「手番側が 1 手パスしたら相手に連続リーチがあるか」を 1 回だけ調べ、無ければ孫の連続リーチを省く
static thread_local int FASTPN = 1;
static thread_local u64 preCut = 0, rcCut = 0, rcFull = 0, psNo = 0, psYes = 0;
static thread_local int GM = 1, RUM = 1, LZM = 0, TIE = 1;                     // K6: 速い節点 midG を使うか、競走の結果を使い回すか、競走で負けた子の孫の定理を後回しにするか
static bool cfg2(const char* k, double v){ struct { const char* n; int* p; } I[] = {{"why", &WHYAB}, {"fclo", &FCLO}, {"fglo", &FGLO}, {"cfn", &CFN}, {"lmul", &LMUL}, {"ladd", &LADD}, {"rord", &RORD}, {"pass", &PASS}, {"fast", &FASTPN}}; for (auto& d : I) if (!strcmp(k, d.n)){ *d.p = (int)v; return true; }
	if (!strcmp(k, "rm")) RM = v; else if (!strcmp(k, "ra")) RA = v; else if (!strcmp(k, "skk")) SKK = v; else if (!strcmp(k, "g")) GM = (int)v; else if (!strcmp(k, "nc")) NCMODE = (int)v; else if (!strcmp(k, "ru")) RUM = (int)v; else if (!strcmp(k, "lz")) LZM = (int)v; else if (!strcmp(k, "tie")) TIE = (int)v; else return OL6::cfg(k, v); return true; }
static inline bool fastOK(){ return FASTPN && DLZ && ABLZ && VC::on == 3 && VC::la == 1 && !VC::nm && !LEAF::lazy && !LEAF::Don && !CFL::on && !VT::on && ER1 && STORELEAF && INITMODE == 0; }
// ---- αβ ---- 予算の中で決まれば true、aw = 攻め側が勝つか
static inline bool abSolve(u64 me, u64 you, bool isOR, bool& aw){ abCalls++;
	if (WHYAB){ AB2W::attW = ATT == 1; const u64 n0 = AB2W::nodes; AB2W::nodeLimit = n0 + ABBUD; aw = AB2W::solve(me, you, isOR); abnodes += AB2W::nodes - n0; if (AB2W::aborted) return false; }
	else { if (!AB2::TT) AB2::init(AB2BITS); AB2::attW = ATT == 1; const u64 n0 = AB2::nodes; AB2::nodeLimit = n0 + ABBUD; aw = AB2::solve(me, you, isOR); abnodes += AB2::nodes - n0; if (AB2::aborted) return false; }
	abSolved++; return true; }
// αβ が予算切れになった局面の覚え書き(同じ局面に 2 度当てない。取り違えても、当てないか、当て直すだけ)
static const int ABFN = 1 << 12; static thread_local u64 abFail[ABFN];
static inline u64 abKey(u64 a, u64 b){ return hsh(a, b) * 2 + ATT; }
// ---- 置換表 ---- lookup と同じ。lf = まだ展開していない葉(pn には値の代わりに OL6::pack の値が入っている)
static inline bool look6(u64 a, u64 b, u32& pn, u32& dn, bool& lf){
	E* bk = TT + ((hsh(a, b) & mask) & ~3ull); bool cross = false; lf = false;
	for (int i = 0; i < 4; i++) if (bk[i].a == a && bk[i].b == b && (bk[i].pn | bk[i].dn)){
		if ((int)(bk[i].att & 1) == ATT){ lf = (bk[i].att & 62u) == 62u; if (lf && !OL6::ON) return lf = false; pn = bk[i].pn; dn = bk[i].dn; return true; }
		if (bk[i].pn == 0) cross = true; }
	if (cross){ pn = INF; dn = 0; crossHits++; return true; }
	return false; }
// ---- 節点 ----
static u32 midF(u64 me, u64 you, u64 ok, bool isOR, u32 thpn, u32 thdn, u32& opn, u32& odn, u64 qa, u64 qb){   // qa・qb = (me, you) の正規化
	nodes++; if (nodes > nodeLimit) aborted = true;
	if ((nodes & 15) == 0 && K2_OVER()){ aborted = true; timeout = true; }
	const u64 occP = me | you, empP = ~occP, mvP = (occP << 16 | 0xffffull) & empP; const int st = __builtin_popcountll(occP);
	if (st >= LEAFAB){ const u64 fk = abKey(qa, qb) | 2; u64& fe = abFail[(fk >> 20) & (ABFN - 1)]; if (fe != fk){ bool aw; if (abSolve(me, you, isOR, aw)){ opn = aw ? 0 : INF; odn = aw ? INF : 0; return 1; } fe = fk; } }
	const bool cAtt = !isOR, ol = OL6::ON;                                                                  // cAtt = 子の手番側が攻め側か
	u64 ca[16], cb[16], cyou[16], cok[16], cmvA[16], wXA[16], wYA[16]; u32 cpn[16], cdn[16]; int cv[16], ord[16], osc[16], n = 0; bool hit[16], un[16];
	for (u64 t = ok; t; t &= t - 1){ const int c = __builtin_ctzll(t), sc = K2::score(me, you, c); int j = n++; while (j && osc[j-1] < sc){ ord[j] = ord[j-1]; osc[j] = osc[j-1]; j--; } ord[j] = c; osc[j] = sc; }
	const u64 rmP = Board::reach(me) & empP, ryP = Board::reach(you) & empP;                                // 親のリーチ。子と孫のリーチは差分で作る
	for (int i = 0; i < n; i++){ canon(you, me | 1ull << ord[i], ca[i], cb[i]); const char* p = (const char*)(TT + ((hsh(ca[i], cb[i]) & mask) & ~3ull)); __builtin_prefetch(p); __builtin_prefetch(p + 64); }
	auto sel = [&](int i) -> u32 { return isOR ? cpn[i] : cdn[i]; };                                         // 親が選ぶ側の数。0 = この子に進めば手番側の目的が達せられる
	auto done = [&](){ preCut++; opn = isOR ? 0 : INF; odn = isOR ? INF : 0; return 1u; };
	auto mk = [&](int i){ const int c = ord[i]; const u64 b = 1ull << c; cyou[i] = me | b; cmvA[i] = (mvP ^ b) | b << 16; wXA[i] = ryP & ~b; wYA[i] = (rmP | K2::reachAdd(cyou[i], you, c)) & ~b; };   // 子: 手番側 X = you、相手 Y = me + c
	OL6::Par pr; OL6::Lf lf[16], f0[16]; if (ol) pr = OL6::par(isOR ? me : you, isOR ? you : me, cAtt, st + 1);
	auto setL = [&](int i, const OL6::Lf& f){ lf[i] = f; un[i] = true; OL6::val(pr, f, ord[i], 1, cpn[i], cdn[i]); };
	// (a) 置換表
	for (int i = 0; i < n; i++){ cok[i] = 0; cv[i] = 9; hit[i] = look6(ca[i], cb[i], cpn[i], cdn[i], un[i]); if (un[i]) setL(i, OL6::unpack(cpn[i])); if (hit[i] && !sel(i)) return done(); }
	// (b) 終端判定と定理
	const int fcl = CFN && nodes > 1 ? 99 : FCLO;
	for (int i = 0; i < n; i++) if (!hit[i]){ mk(i); cv[i] = term2(you, cyou[i], cmvA[i], wXA[i], wYA[i], cok[i], fcl, 99); evals++; if (cv[i] != 2){ leafpd(cv[i], !isOR, cok[i], cpn[i], cdn[i]); if (!sel(i)) return done(); } }
	// (c) 競走
	u32 bk = ol ? INF : 64; int seq[16], ns = 0; u32 ev[16];
	for (int i = 0; i < n; i++) if (hit[i]) bk = min(bk, sel(i)); else if (cv[i] != 2){ store(ca[i], cb[i], cpn[i], cdn[i], 1); bk = min(bk, sel(i)); } else { u32 e = 0; if (ol){ f0[i] = OL6::leaf(pr, ord[i], wXA[i], wYA[i], cmvA[i]); if (RORD) e = OL6::sel(pr, f0[i], ord[i], max(1, (int)lrint(SKK * __builtin_popcountll(cok[i])))); } int j = ns++; while (j && ev[j-1] > e){ seq[j] = seq[j-1]; ev[j] = ev[j-1]; j--; } seq[j] = i; ev[j] = e; }
	u64 sv = 0, gk = 0;                                                                                     // 前の兄弟で助かった応手・決め手になった応手(とその真上)
	for (int s = 0; s < ns; s++){ const int i = seq[s]; const u64 cm = you, cy = cyou[i], cmv = cmvA[i], wX = wXA[i], wY = wYA[i]; const int m = __builtin_popcountll(cok[i]);
		if (vcwin(cm, cy, cmv, wX, wY)) cv[i] = 1;                                                              // 子の手番側に連続リーチの勝ち
		else { const u64 lim = !ol ? (u64)bk * LMUL + LADD : bk >= INF ? 99 : OL6::klim(pr, f0[i], ord[i], bk * RM + RA, m);
			const bool nov = PASS && m >= 2 && !(wY & cmv) && VC2::winP(cy, cm, cmv, wY, wX) == 0; PASS && (nov ? psNo++ : psYes++);
			u64 left = cok[i], nsv = 0; int k = 0, tested = 0; bool good = false, cut = false;                    // k = 未決の応手の数
			for (int ph = 0; ph < 3 && !good && !cut; ph++) for (u64 t = left & (ph == 0 ? gk : ph == 1 ? sv : ~0ull); t; t &= t - 1){ const int c2 = __builtin_ctzll(t); const u64 gb = 1ull << c2, gy = cm | gb, gmv = (cmv ^ gb) | gb << 16, wGm = wY & ~gb, wGy = (wX | K2::reachAdd(gy, cy, c2)) & ~gb; u64 gok = 0; left ^= gb; tested++; VC::laEv++;   // 孫: 手番側 = cy
				int gv = term2(cy, gy, gmv, wGm, wGy, gok, 99, 99);
				if (gv == 2){ if (!nov && vcwin(cy, gy, gmv, wGm, wGy)) continue; if (st + 2 >= FGLO) gv = theo2(cy, gy, gmv, wGm, wGy, FGLO, 99); }   // 連続リーチを先に調べ、無かったものにだけ定理を当てる(順番を変えても結果は同じ)
				if (gv == -1 || (gv == 0 && !cAtt)){ good = true; gk = gb | gb << 16; break; }                       // 子の手番側の目的が達せられる応手(攻め側なら勝ち、守り側なら負けない)
				if (gv == 2){ nsv |= gb; if ((u64)++k > lim && left){ cut = true; break; } } }
			if (good){ cv[i] = cAtt ? 1 : 0; VC::laHit++; }
			else { sv = nsv | nsv << 16;
				if (!k){ cv[i] = -1; VC::laHit++; }                                                                  // 全部の応手が駄目(打ち切りなら k > lim >= 0 なので、ここには来ない)
				else { if (cut){ rcCut++; k += (k * __builtin_popcountll(left) + tested - 1) / tested; } else rcFull++;
					if (ol) setL(i, OL6::atK(f0[i], cAtt, k)); else { cpn[i] = isOR ? k : 1; cdn[i] = isOR ? 1 : k; } bk = min(bk, sel(i)); } } }
		if (cv[i] != 2) leafpd(cv[i], !isOR, cok[i], cpn[i], cdn[i]);
		if (un[i]) store(ca[i], cb[i], OL6::pack(lf[i]), 1, 1, true); else store(ca[i], cb[i], cpn[i], cdn[i], 1);
		if (!sel(i)) return done(); }
	u64 work = 1;
	while (true){
		if (ol && pr.ver != OL6::ver){ OL6::refresh(pr); for (int i = 0; i < n; i++) if (un[i]) OL6::val(pr, lf[i], ord[i], 1, cpn[i], cdn[i]); }   // 重みが変わったので、まだ展開していない子の値を作り直す
		u64 pn, dn; int best = -1; u32 b1 = INF + 1, b2 = INF + 1;                                             // 攻め番: pn 最小、守り番: dn 最小
		if (isOR){ pn = INF; dn = 0; for (int i = 0; i < n; i++){ dn += cdn[i]; if (cpn[i] < b1){ b2 = b1; b1 = cpn[i]; best = i; } else if (cpn[i] < b2) b2 = cpn[i]; } pn = b1; }
		else { dn = INF; pn = 0; for (int i = 0; i < n; i++){ pn += cpn[i]; if (cdn[i] < b1){ b2 = b1; b1 = cdn[i]; best = i; } else if (cdn[i] < b2) b2 = cdn[i]; } dn = b1; }
		if (isOR){ opn = sat(pn); odn = !b1 ? INF : (u32)min<u64>(dn, INF - 1); } else { odn = sat(dn); opn = !b1 ? INF : (u32)min<u64>(pn, INF - 1); }
		if (opn >= thpn || odn >= thdn || aborted) break;
		u32 cthpn, cthdn; auto eps = [](u32 x)->u32{ u64 y = (u64)x + x / 4 + 1; return sat(y); };
		if (isOR){ cthpn = min(thpn, eps(b2 > INF ? INF : b2)); const u64 So = dn - cdn[best]; cthdn = max(cdn[best] + 1, thdn > So ? sat((u64)thdn - So) : 0u); }
		else { cthdn = min(thdn, eps(b2 > INF ? INF : b2)); const u64 So = pn - cpn[best]; cthpn = max(cpn[best] + 1, thpn > So ? sat((u64)thpn - So) : 0u); }
		if (cv[best] == 9){ mk(best); const u64 ow = wYA[best] & cmvA[best]; cok[best] = (ow ? ow : cmvA[best]) & ~(wYA[best] >> 16); cv[best] = 2; }   // 表に未決として入っている子は、入れたときに終端判定が「未定」だった
		const u64 ab0 = abnodes, la0 = VC::laEv;
		const u32 w = midF(you, cyou[best], cok[best], !isOR, cthpn, cthdn, cpn[best], cdn[best], ca[best], cb[best]);
		if (un[best]){ un[best] = false; if (st + 1 >= LEAFAB && (!cpn[best] || !cdn[best])) OL6::learn(isOR ? cyou[best] : you, isOR ? you : cyou[best], st + 1, cAtt, lf[best], cpn[best] == 0, 0.24 * (double)(abnodes - ab0) + (double)(VC::laEv - la0)); }   // αβ で答えが出た子から学ぶ
		work += w;
		store(ca[best], cb[best], cpn[best], cdn[best], w);
	}
	return sat(work);
}
// 打ち切りで終わったとき: 根の子のうち、まだ展開していないものの表の項目には、証明数の代わりに OL6::pack の値が入っている。呼び出し側(c_t_leaf の「手がかり」)が lookup で証明数・反証数を読めるように、ふつうの値に直しておく
static void rootVals(u64 me, u64 you, u64 ok, bool isOR){ if (!OL6::ON) return; OL6::Par pr = OL6::par(isOR ? me : you, isOR ? you : me, !isOR, __builtin_popcountll(me | you) + 1);
	for (u64 t = ok; t; t &= t - 1){ const int c = __builtin_ctzll(t); u64 a, b; u32 pn, dn; bool lf; canon(you, me | 1ull << c, a, b); if (look6(a, b, pn, dn, lf) && lf){ OL6::val(pr, OL6::unpack(pn), c, 1, pn, dn); store(a, b, pn, dn, 1); } } }
static thread_local u32 outDead = 0;                                                                                    // midG が戻るときに置く: 手番側に悪いと分かった手(柱の 16 ビット)
static inline u32 colOf(u64 x){ return (u32)((x | x >> 16 | x >> 32 | x >> 48) & 0xffff); }
static inline u64 repc(u32 m){ return (m & 0xffffull) * 0x0001000100010001ull; }
// ---- ここから K6_証明数の理論/m_k6_fast.hpp ----
// c_t_y48_v2.hpp の df-pn の節点 midF を、同じ探し方のまま安くした形(第 23 波 K6、12-25 02:40)。namespace PN の中、midF の後ろに読み込む。
// 答えの正しさに関わる判定(終端・定理・連続リーチ・αβ・表)は midF と同じ関数を、同じ局面に使う。違いは次の 5 つ。
//  1. 葉の値(OL6::val)を、対数で足してから 8 個まとめて exp にする(1 回の作り直しで exp 4 回 × 8 個)。式は同じで、丸めだけが違う。
//  2. 子の鍵を最初に作って表の行を呼んでおき、待っている間に親の重みの和とリーチを計算する。
//  3. 子の点数付けと並べ替えは、表に無い子だけにする(再訪では要らない)。
//  4. 表の 4 件を 1 度に照合し、追い出す項目を分岐なしで選ぶ。
//  5. RUM = 1 で、正規化を省く根(NOCAN)では、競走で分かったこと(手番側に悪い応手、決まらない応手)を子の項目に残し、展開と再訪で使い回す。
#ifndef NPROF   // 時間の内訳を数えるときだけ中身がある
#undef NPD
#undef NPS
#undef NPC
#define NPD(i)
#define NPS(i)
#define NPC(i, v)
#endif
//
// 「負けの印」(手番側に悪いと分かった応手の 16 ビット)が正しい理由
//  (1) 印は、表の項目に書いてある盤面(a・b)と問い(att の 0 ビット目)についての事実である:「この局面でこの柱に打つと、手番側の目的が達せられない、と証明されている」。根や探索の順番には関係しない。
//      付ける所は 2 つだけ。葉の項目: 競走で実際に調べ終えた応手のうち、終端判定・連続リーチ・定理のどれかが「子の手番側に悪い」と答えたもの。展開した節点の項目: 子の値が「確定で悪い」(親が選ぶ側の数が無限大)になったもの。
//      どちらも、展開したときに midF が同じ局面(子に 1 手足した盤面)・同じ問いに当てる同じ関数の答えか、探索で出た確定の答えである。
//  (2) 競走を途中でやめたとき、まだ調べていない応手(left)は、上の 16 ビットに別に残す。印 = 打てる手 −(決まらなかった手 ∪ 調べていない手)なので、調べていない手に印は付かない。
//  (3) 印の使い道は「悪い応手を一覧から外す」ことだけ。悪い応手は、選ぶ側の最小には無限大、もう一方の和には 0 を足すだけなので、外しても節点の値は変わらない。未決の節点には悪くない応手が必ず 1 つ以上ある(全部悪ければ、その節点はもう確定している)。
//  (4) 葉から葉へ表を残すとき: 印を書くのも使うのも、正規化を省く根(NOCAN)だけ。そのとき a・b は写していない盤面そのものなので、印の柱の向きは、いつも項目に書いてある盤面の向きと同じ。正規化をする根は、印を書かず(0 を書く)、読んでも使わない(ru = false)。
//      だから、省く根と省かない根が混ざっても、表を消す必要は無い。別の根で付いた印も、同じ盤面・同じ問いの事実なので、そのまま正しい。
//  (5) 省いてよいかは、prove を呼ぶたびに、その根の石で決め直す(symBreaks: 恒等以外の 7 つの対称のどれで写しても、同じマスで色の違う石があるか)。
//  「決まらない応手」の印は、調べ直しを省くためだけに使う(間違っていても、判定を 1 回損するだけで、答えは変わらない)。
namespace OV {
struct PV { float t, l0, l1; u32 ver; int st, sd, n2[2]; u64 A, D; bool cAtt; };                         // 親の節点ごと: l0・l1 = 負け・勝ちの費用の対数(子に共通の部分)
alignas(32) static thread_local float G1[2][2][24], G2[2][2][24], G3[2][2][24], G4[2][2][24]; static thread_local float cst[2][2][2][65], al[2][2], kq[2][2][2];   // pn(k) = e1·G1 + e2·G2、dn(k) = e3·G3 + e4·G4
static void prep(){ using namespace OL6; for (int q = 0; q < 2; q++) for (int c = 0; c < 2; c++){ al[q][c] = a_[q][c][2]; for (int y = 0; y < 2; y++){ kq[q][c][y] = (float)(KG * Q3[q][c][y][2]); for (int st = 0; st < 65; st++) cst[q][c][y][st] = (float)(log((double)UNITS) + GC * (Q3[q][c][y][0] + Q3[q][c][y][1] * (40 - st) - log(C0))); }
	for (int k = 0; k < 24; k++){ const int j = k < 1 ? 1 : k > 16 ? 16 : k; const float W = PK[q][c][1][j], L = PK[q][c][0][j], P = PT[q][c][j]; G1[q][c][k] = W; G2[q][c][k] = L * P; G3[q][c][k] = L; G4[q][c][k] = W / P; } } }
static inline __m256 s1(float x){ return _mm256_set1_ps(x); }
static inline __m256 exp8(__m256 x){                                                                     // e^x(相対誤差 1e-6 くらい)。−87〜88 に切り詰める。数でない値は e^−87 になる
	x = _mm256_min_ps(_mm256_max_ps(x, s1(-87.0f)), s1(88.0f)); const __m256 n = _mm256_round_ps(_mm256_mul_ps(x, s1(1.44269504f)), _MM_FROUND_TO_NEAREST_INT | _MM_FROUND_NO_EXC);
	const __m256 r = _mm256_fnmadd_ps(n, s1(-2.12194440e-4f), _mm256_fnmadd_ps(n, s1(0.693359375f), x)); __m256 p = s1(1.9875691500e-4f);
	p = _mm256_fmadd_ps(p, r, s1(1.3981999507e-3f)); p = _mm256_fmadd_ps(p, r, s1(8.3334519073e-3f)); p = _mm256_fmadd_ps(p, r, s1(4.1665795894e-2f)); p = _mm256_fmadd_ps(p, r, s1(1.6666665459e-1f)); p = _mm256_fmadd_ps(p, r, s1(5.0000001201e-1f));
	p = _mm256_add_ps(_mm256_fmadd_ps(p, _mm256_mul_ps(r, r), r), s1(1.0f));
	return _mm256_mul_ps(p, _mm256_castsi256_ps(_mm256_slli_epi32(_mm256_add_epi32(_mm256_cvtps_epi32(n), _mm256_set1_epi32(127)), 23))); }
static inline float hs(__m256 x){ const __m128 a = _mm_add_ps(_mm256_castps256_ps128(x), _mm256_extractf128_ps(x, 1)), b = _mm_add_ps(a, _mm_movehl_ps(a, a)); return _mm_cvtss_f32(_mm_add_ss(b, _mm_shuffle_ps(b, b, 1))); }
static inline void refresh(PV& p){ const __m256i bit = _mm256_setr_epi32(1, 2, 4, 8, 16, 32, 64, 128); u64 a = p.A & ~OL6::rootOcc, d = p.D & ~OL6::rootOcc; __m256 sa = _mm256_setzero_ps(), sd = sa, ca = sa, cd = sa;
	for (int j = 0; j < 64; j += 8, a >>= 8, d >>= 8){ const __m256 ma = _mm256_castsi256_ps(_mm256_cmpeq_epi32(_mm256_and_si256(_mm256_set1_epi32((int)(a & 255)), bit), bit)), md = _mm256_castsi256_ps(_mm256_cmpeq_epi32(_mm256_and_si256(_mm256_set1_epi32((int)(d & 255)), bit), bit));
		sa = _mm256_add_ps(sa, _mm256_and_ps(ma, _mm256_loadu_ps(OL6::w[0] + j))); sd = _mm256_add_ps(sd, _mm256_and_ps(md, _mm256_loadu_ps(OL6::w[1] + j))); ca = _mm256_add_ps(ca, _mm256_and_ps(ma, _mm256_loadu_ps(OL6::wc[0] + j))); cd = _mm256_add_ps(cd, _mm256_and_ps(md, _mm256_loadu_ps(OL6::wc[1] + j))); }
	const float s = hs(_mm256_add_ps(sa, sd)), c = hs(_mm256_add_ps(ca, cd)), x = (36 - p.st) * 0.125f, g = (float)OL6::GC; const int q = OL6::ATT, h = p.cAtt;
	p.t = (float)OL6::MS * s + OL6::b[h] + OL6::b[2 + h] * x; p.l0 = cst[q][h][0][p.st] + g * ((float)OL6::MC * c + OL6::bo[0][h] + OL6::bo[0][2 + h] * x); p.l1 = cst[q][h][1][p.st] + g * ((float)OL6::MC * c + OL6::bo[1][h] + OL6::bo[1][2 + h] * x); p.ver = OL6::ver; }
static inline PV par(u64 A, u64 D, bool cAtt, int st){ PV p; p.A = A; p.D = D; p.cAtt = cAtt; p.sd = cAtt ? 1 : 0; p.st = st; p.n2[0] = -1; refresh(p); return p; }
struct Ex { alignas(32) float e1[16], e2[16], e3[16], e4[16]; };                                         // e1 = 勝ちの費用、e2 = 負けの費用 × e^−t、e3 = 負けの費用、e4 = 勝ちの費用 × e^t
static inline void exps(const PV& p, const float* t, const float* c, const int* cell, int n, Ex& E){ const int q = OL6::ATT, h = p.cAtt; const __m256 k1 = s1(kq[q][h][1]), k0 = s1(kq[q][h][0]), ms = s1((float)OL6::MS), mc = s1((float)(OL6::GC * OL6::MC));
	for (int j = 0; j < n; j += 8){ const __m256i id = _mm256_loadu_si256((const __m256i*)(cell + j)); const __m256 T = _mm256_fmadd_ps(ms, _mm256_i32gather_ps(OL6::w[p.sd], id, 4), _mm256_add_ps(_mm256_loadu_ps(t + j), s1(p.t))), m = _mm256_mul_ps(mc, _mm256_i32gather_ps(OL6::wc[p.sd], id, 4)), C = _mm256_loadu_ps(c + j);
		const __m256 W = _mm256_fmadd_ps(k1, C, _mm256_add_ps(m, s1(p.l1))), L = _mm256_fmadd_ps(k0, C, _mm256_add_ps(m, s1(p.l0)));
		_mm256_store_ps(E.e1 + j, exp8(W)); _mm256_store_ps(E.e2 + j, exp8(_mm256_sub_ps(L, T))); _mm256_store_ps(E.e3 + j, exp8(L)); _mm256_store_ps(E.e4 + j, exp8(_mm256_add_ps(W, T))); } }
static inline u32 cl(float x){ return x >= 1 ? (x < 2e7f ? (u32)x : 20000000u) : 1u; }                    // NaN は 1(0 = 確定 にしない)
// まだ展開していない子の値を、まとめて作る。u = 子の番号の一覧(nu 個)
static inline void vals(const PV& p, const float* lt, const float* lc, const int* ord, const int* u, int nu, u32* pn, u32* dn){ alignas(32) float t[16], c[16]; alignas(32) int id[16]; for (int j = 0; j < nu; j++){ t[j] = lt[u[j]]; c[j] = lc[u[j]]; id[j] = ord[u[j]]; } for (int j = nu; j & 7; j++){ t[j] = c[j] = 0; id[j] = 0; }
	Ex E; exps(p, t, c, id, nu, E); alignas(32) int P[16], D[16]; const __m256 one = s1(1.0f), top = s1(2e7f);
	for (int j = 0; j < nu; j += 8){ _mm256_store_si256((__m256i*)(P + j), _mm256_cvttps_epi32(_mm256_min_ps(_mm256_max_ps(_mm256_add_ps(_mm256_load_ps(E.e1 + j), _mm256_load_ps(E.e2 + j)), one), top))); _mm256_store_si256((__m256i*)(D + j), _mm256_cvttps_epi32(_mm256_min_ps(_mm256_max_ps(_mm256_add_ps(_mm256_load_ps(E.e3 + j), _mm256_load_ps(E.e4 + j)), one), top))); }
	for (int j = 0; j < nu; j++){ pn[u[j]] = (u32)P[j]; dn[u[j]] = (u32)D[j]; } }
static inline float at(const Ex& E, int j, const float* a, const float* b, bool dnSide, int k){ return dnSide ? E.e3[j] * a[k] + E.e4[j] * b[k] : E.e1[j] * a[k] + E.e2[j] * b[k]; }
// 値が T 以下である k(1〜m)の数。値は k について減らないので、もとの klim と同じ
static inline int klim(float x, float y, const float* a, const float* b, double T, int m){ if (m > 16) m = 16; const __m256 X = s1(x), Y = s1(y), t = s1((float)T); unsigned r = 0;
	for (int j = 0; j < m; j += 8) r |= (unsigned)_mm256_movemask_ps(_mm256_cmp_ps(_mm256_fmadd_ps(X, _mm256_loadu_ps(a + 1 + j), _mm256_mul_ps(Y, _mm256_loadu_ps(b + 1 + j))), t, _CMP_LE_OQ)) << j; r &= m == 16 ? 0xffffu : (1u << m) - 1; return __builtin_popcount(r); }
// 筋の数: 「一方が 2 個、もう一方が 0 個」
static inline void two(__m256i A, __m256i D, unsigned& a, unsigned& d){ const __m256i z = _mm256_setzero_si256(), m1 = _mm256_set1_epi64x(-1); const __m256i a1 = _mm256_and_si256(A, _mm256_add_epi64(A, m1)), a2 = _mm256_and_si256(a1, _mm256_add_epi64(a1, m1)), d1 = _mm256_and_si256(D, _mm256_add_epi64(D, m1)), d2 = _mm256_and_si256(d1, _mm256_add_epi64(d1, m1));
	const __m256i a10 = _mm256_cmpeq_epi64(a1, z), d10 = _mm256_cmpeq_epi64(d1, z); a = _mm256_movemask_pd(_mm256_castsi256_pd(_mm256_and_si256(_mm256_andnot_si256(a10, _mm256_cmpeq_epi64(a2, z)), _mm256_cmpeq_epi64(D, z)))); d = _mm256_movemask_pd(_mm256_castsi256_pd(_mm256_and_si256(_mm256_andnot_si256(d10, _mm256_cmpeq_epi64(d2, z)), _mm256_cmpeq_epi64(A, z)))); }
static inline void lines2(u64 A, u64 D, int* n2){ const __m256i a = _mm256_set1_epi64x((long long)A), d = _mm256_set1_epi64x((long long)D); int x = 0, y = 0; for (int l = 0; l < 76; l += 4){ const __m256i L = _mm256_loadu_si256((const __m256i*)(LINES.data() + l)); unsigned p, q; two(_mm256_and_si256(a, L), _mm256_and_si256(d, L), p, q); x += __builtin_popcount(p); y += __builtin_popcount(q); } n2[0] = x; n2[1] = y; }
// OL6::leaf の t(固定の式 1)。X・Y = 子の手番側・相手のリーチ、mv = 子で置けるマス
static inline float leafT(PV& p, int cell, u64 X, u64 Y, u64 mv){ const float *a = OL6::a_[OL6::ATT][p.cAtt], *u = OL6::co[OL6::ATT][p.cAtt][p.st]; float t = a[0] + a[1] * (40 - p.st); auto pc = [](u64 x){ return __builtin_popcountll(x); };
	const u64 TA = (p.cAtt ? X : Y) & ~mv, TD = (p.cAtt ? Y : X) & ~mv; for (int z = 1; z < 4; z++) t += u[z - 1] * pc(TA >> 16 * z & 0xffff) + u[2 + z] * pc(TD >> 16 * z & 0xffff);
	if (p.n2[0] < 0) lines2(p.A, p.D, p.n2);
	const u64 M = p.sd ? p.D : p.A, O = p.sd ? p.A : p.D; const __m256i m = _mm256_set1_epi64x((long long)M), o = _mm256_set1_epi64x((long long)O), z = _mm256_setzero_si256(), m1 = _mm256_set1_epi64x(-1); unsigned up = 0, dw = 0, od = 0;
	for (int j = 0; j < 8; j += 4){ const __m256i L = K2::ld(K2::CL8[cell] + j), ok = _mm256_cmpeq_epi64(L, m1), x = _mm256_and_si256(m, L), y = _mm256_and_si256(o, L), x1 = _mm256_and_si256(x, _mm256_add_epi64(x, m1)), x2 = _mm256_and_si256(x1, _mm256_add_epi64(x1, m1)), y1 = _mm256_and_si256(y, _mm256_add_epi64(y, m1)), y2 = _mm256_and_si256(y1, _mm256_add_epi64(y1, m1));
		const __m256i x0 = _mm256_cmpeq_epi64(x, z), x10 = _mm256_cmpeq_epi64(x1, z), x20 = _mm256_cmpeq_epi64(x2, z), y0 = _mm256_cmpeq_epi64(y, z), y10 = _mm256_cmpeq_epi64(y1, z), y20 = _mm256_cmpeq_epi64(y2, z), live = _mm256_andnot_si256(ok, y0);
		up += __builtin_popcount(_mm256_movemask_pd(_mm256_castsi256_pd(_mm256_and_si256(live, _mm256_andnot_si256(x0, x10))))); dw += __builtin_popcount(_mm256_movemask_pd(_mm256_castsi256_pd(_mm256_and_si256(live, _mm256_andnot_si256(x10, x20))))); od += __builtin_popcount(_mm256_movemask_pd(_mm256_castsi256_pd(_mm256_andnot_si256(ok, _mm256_and_si256(x0, _mm256_andnot_si256(y10, y20)))))); }
	int n[2] = {p.n2[0], p.n2[1]}; n[p.sd] += (int)up - (int)dw; n[!p.sd] -= (int)od; return t + u[6] * n[0] + u[7] * n[1]; }
} // namespace OV

// ---- 置換表の 1 行(4 件)----
static inline unsigned match4(const E* bk, u64 a, u64 b){ const __m128i k = _mm_set_epi64x((long long)b, (long long)a); unsigned r = 0; for (int i = 0; i < 4; i++) r |= (unsigned)(_mm_movemask_epi8(_mm_cmpeq_epi64(_mm_loadu_si128((const __m128i*)&bk[i]), k)) == 0xffff) << i; return r; }
static inline bool lookG(const E* bk, u64 a, u64 b, u32& pn, u32& dn, bool& lf, u32& inf){ bool cross = false; lf = false; for (unsigned m = match4(bk, a, b); m; m &= m - 1){ const E& e = bk[__builtin_ctz(m)]; if (!(e.pn | e.dn)) continue; if ((int)(e.att & 1) == ATT){ lf = (e.att & 62u) == 62u; pn = e.pn; dn = e.dn; inf = lf ? (e.att & 64u ? dn : 0) : e.att >> 8 & 0xffffu; return true; } if (e.pn == 0) cross = true; }
	if (cross){ pn = INF; dn = 0; crossHits++; return true; } return false; }
static inline void storeG(E* bk, u64 a, u64 b, u32 pn, u32 dn, u32 work, u32 xb, bool known){               // known = 同じ局面の項目が無いと分かっている
	E* r = nullptr; if (!known) for (unsigned m = match4(bk, a, b); m; m &= m - 1){ const int i = __builtin_ctz(m); if ((int)(bk[i].att & 1) == ATT){ r = bk + i; break; } }
	if (!r){ auto wt = [](const E& e){ return (u64)e.work << ((e.pn == 0) | (e.dn == 0) ? 2 : 0); }; const u64 w0 = wt(bk[0]), w1 = wt(bk[1]), w2 = wt(bk[2]), w3 = wt(bk[3]); const int i = w1 < w0, j = w3 < w2 ? 3 : 2; const u64 wi = w1 < w0 ? w1 : w0, wj = w3 < w2 ? w3 : w2; r = bk + (wj < wi ? j : i); }   // 同じ重みなら番号の小さいほう(store と同じ)
	r->a = a; r->b = b; r->att = ATT | xb; r->pn = pn; r->dn = dn; r->work = work; }
// ---- 節点 ---- 引数の kn・dd は midF と同じ
static u32 midG(u64 me, u64 you, u64 ok, bool isOR, u32 thpn, u32 thdn, u32& opn, u32& odn, u64 qa, u64 qb, u64 kn = 0, u32 dd = 0, bool kt = true){   // kt = kn の手に定理も当ててある
#ifdef NPROF
	u64 np_[8] = {0}; int cls_ = 0; npLast = __rdtsc();
#endif
	nodes++; if (nodes > nodeLimit) aborted = true;
	if ((nodes & 15) == 0 && K2_OVER()){ aborted = true; timeout = true; }
	const u64 occP = me | you, empP = ~occP, mvP = (occP << 16 | 0xffffull) & empP; const int st = __builtin_popcountll(occP);
	if (st >= LEAFAB){ const u64 fk = abKey(qa, qb) | 2; u64& fe = abFail[(fk >> 20) & (ABFN - 1)]; if (fe != fk){ bool aw; if (abSolve(me, you, isOR, aw)){ opn = aw ? 0 : INF; odn = aw ? INF : 0; outDead = 0; NPS(1) NPC(5, 1); return 1; } fe = fk; NPS(1) } }
	NPD(0)
	const bool cAtt = !isOR, ru = RUM && NOCAN;                                                             // cAtt = 子の手番側が攻め側か
	u64 ca[16], cb[16], cyou[16], cok[16], cmvA[16], wXA[16], wYA[16]; u32 cpn[16], cdn[16], cin[16]; E* bkt[16]; int cv[16], ord[16], n = 0; bool hit[16], un[16]; float lt[16], lc[16];
	for (u64 t = ok; t; t &= t - 1, n++){ const int c = __builtin_ctzll(t); ord[n] = c; canon(you, me | 1ull << c, ca[n], cb[n]); bkt[n] = TT + ((hsh(ca[n], cb[n]) & mask) & ~3ull); __builtin_prefetch(bkt[n]); __builtin_prefetch((const char*)bkt[n] + 64); }
	NPD(4)
	const u64 rmP = Board::reach(me) & empP, ryP = Board::reach(you) & empP;                                // 親のリーチ。子と孫のリーチは差分で作る
	NPD(3)
	auto sel = [&](int i) -> u32 { return isOR ? cpn[i] : cdn[i]; };                                         // 親が選ぶ側の数。0 = この子に進めば手番側の目的が達せられる
	auto done = [&](){ preCut++; opn = isOR ? 0 : INF; odn = isOR ? INF : 0; outDead = 0; return 1u; };
	auto mk = [&](int i){ const int c = ord[i]; const u64 b = 1ull << c; cyou[i] = me | b; cmvA[i] = (mvP ^ b) | b << 16; wXA[i] = ryP & ~b; wYA[i] = (rmP | K2::reachAdd(cyou[i], you, c)) & ~b; };   // 子: 手番側 X = you、相手 Y = me + c
	OV::PV pr = OV::par(isOR ? me : you, isOR ? you : me, cAtt, st + 1);
	NPD(5)
	// (a) 置換表
	int ul[16], nl = 0, uh[16], nh = 0;                                                                     // ul = 表にある、まだ展開していない子、uh = 表に無い子
	for (int i = 0; i < n; i++){ cok[i] = 0; cv[i] = 9; cin[i] = 0; hit[i] = lookG(bkt[i], ca[i], cb[i], cpn[i], cdn[i], un[i], cin[i]); ul[nl] = i; nl += un[i]; uh[nh] = i; nh += !hit[i]; }
	NPD(6)
	for (int j = 0; j < nl; j++){ const int i = ul[j]; const OL6::Lf f = OL6::unpack(cpn[i]); lt[i] = f.t; lc[i] = f.c; }
	if (nl) OV::vals(pr, lt, lc, ord, ul, nl, cpn, cdn);
	NPD(7)
#ifdef NPROF
	cls_ = nh ? 0 : 1; for (int i = 0; i < n; i++) if (hit[i] && !sel(i)) cls_ = 2;
	for (int i = 0; i < 8; i++) npT[cls_][i] += np_[i];
	NPC(0, 1); NPC(2, n); NPC(3, nl);
#endif
	for (int i = 0; i < n; i++) if (hit[i] && !sel(i)) return done();
	if (nh){
		{ int sc[16]; for (int j = 0; j < nh; j++){ const int i = uh[j], x = K2::score(me, you, ord[i]); int q = j; while (q && sc[q - 1] < x){ sc[q] = sc[q - 1]; uh[q] = uh[q - 1]; q--; } sc[q] = x; uh[q] = i; } }   // 点数の大きい順(同点はマスの順)
		NPS(2)
		// (b) 終端判定と定理
		const int fcl = CFN && nodes > 1 ? 99 : FCLO;
		for (int j = 0; j < nh; j++){ const int i = uh[j]; mk(i); if (kn >> ord[i] & 1){ const u64 ow = wYA[i] & cmvA[i]; cok[i] = (ow ? ow : cmvA[i]) & ~(wYA[i] >> 16); cv[i] = kt || ow || st + 1 < fcl ? 2 : theo2(you, cyou[i], cmvA[i], wXA[i], wYA[i], fcl, 99); if (cv[i] == 2) continue; } else cv[i] = term2(you, cyou[i], cmvA[i], wXA[i], wYA[i], cok[i], fcl, 99); evals++; if (cv[i] != 2){ leafpd(cv[i], !isOR, cok[i], cpn[i], cdn[i]); if (!sel(i)){ NPS(8) return done(); } } }
		NPS(8)
		// (c) 競走
		u32 bk = INF; int seq[16], ns = 0; u32 ev[16]; for (int i = 0; i < n; i++) if (hit[i]) bk = min(bk, sel(i));
		alignas(32) float ft[16], f0[16] = {0}; alignas(32) int id[16] = {0}; int rc[16], nr = 0; for (int j = 0; j < nh; j++){ const int i = uh[j]; if (cv[i] != 2){ storeG(bkt[i], ca[i], cb[i], cpn[i], cdn[i], 1, 0, true); bk = min(bk, sel(i)); } else { rc[nr] = i; id[nr] = ord[i]; ft[nr++] = OV::leafT(pr, ord[i], wXA[i], wYA[i], cmvA[i]); } }
		for (int j = nr; j & 7; j++) ft[j] = 0;
		OV::Ex E; if (nr) OV::exps(pr, ft, f0, id, nr, E); const float *a1 = cAtt ? OV::G3[ATT][1] : OV::G1[ATT][0], *a2 = cAtt ? OV::G4[ATT][1] : OV::G2[ATT][0], *b1_ = cAtt ? OV::G1[ATT][1] : OV::G3[ATT][0], *b2_ = cAtt ? OV::G2[ATT][1] : OV::G4[ATT][0];   // a = 親が選ぶ側の値の係数、b = もう一方
		for (int j = 0; j < nr; j++){ u32 e = 0; if (RORD) e = OV::cl(OV::at(E, j, a1, a2, cAtt, max(1, (int)lrint(SKK * __builtin_popcountll(cok[rc[j]]))))); int q = ns++; while (q && ev[q - 1] > e){ seq[q] = seq[q - 1]; ev[q] = ev[q - 1]; q--; } seq[q] = j; ev[q] = e; }
		NPS(9)
		u64 sv = 0, gk = 0;                                                                                    // 前の兄弟で助かった応手・決め手になった応手(とその真上)
		for (int s = 0; s < ns; s++){ const int jr = seq[s], i = rc[jr]; const u64 cm = you, cy = cyou[i], cmv = cmvA[i], wX = wXA[i], wY = wYA[i]; const int m = __builtin_popcountll(cok[i]); un[i] = false;
			const bool vw_ = !(kn >> ord[i] & 1) && vcwin(cm, cy, cmv, wX, wY); NPS(10) if (vw_) cv[i] = 1;        // 子の手番側に連続リーチの勝ち
			else { const int lim = bk >= INF ? 99 : OV::klim(cAtt ? E.e3[jr] : E.e1[jr], cAtt ? E.e4[jr] : E.e2[jr], a1, a2, bk * RM + RA, m);
				const bool lz = LZM && st + 2 >= FGLO; struct Pd { u64 gy, gmv, m, y, gb; } pd[16]; int npd = 0;
				u64 left = cok[i], nsv = 0; int k = 0, tested = 0; bool good = false, cut = false;                   // k = 未決の応手の数
				for (int ph = 0; ph < 3 && !good && !cut; ph++) for (u64 t = left & (ph == 0 ? gk : ph == 1 ? sv : ~0ull); t; t &= t - 1){ const int c2 = __builtin_ctzll(t); const u64 gb = 1ull << c2, gy = cm | gb, gmv = (cmv ^ gb) | gb << 16, wGm = wY & ~gb, wGy = (wX | K2::reachAdd(gy, cy, c2)) & ~gb; u64 gok = 0; left ^= gb; tested++; VC::laEv++;   // 孫: 手番側 = cy
					int gv = term2(cy, gy, gmv, wGm, wGy, gok, 99, 99);
					if (gv == 2){ if (vcwin(cy, gy, gmv, wGm, wGy)) continue; if (lz) pd[npd++] = {gy, gmv, wGm, wGy, gb}; else if (st + 2 >= FGLO) gv = theo2(cy, gy, gmv, wGm, wGy, FGLO, 99); }
					if (gv == -1 || (gv == 0 && !cAtt)){ good = true; gk = gb | gb << 16; break; }                      // 子の手番側の目的が達せられる応手
					if (gv == 2){ nsv |= gb; if (++k > lim && left){ cut = true; break; } } }
				if (lz && !good && !cut) for (int j = 0; j < npd; j++){ const Pd& d = pd[j]; const int gv = theo2(cy, d.gy, d.gmv, d.m, d.y, FGLO, 99); if (gv == 2) continue; nsv ^= d.gb; k--; if (gv == -1 || (gv == 0 && !cAtt)){ good = true; gk = d.gb | d.gb << 16; break; } }   // 競走に残った子だけ、決まらなかった孫に定理を当てる
				if (good){ cv[i] = cAtt ? 1 : 0; VC::laHit++; }
				else { sv = nsv | nsv << 16;
					if (!k){ cv[i] = -1; VC::laHit++; }                                                                 // 全部の応手が駄目
					else { cin[i] = ru ? colOf(nsv) | (cut ? colOf(left) << 16 : 0) : 0; if (cut){ rcCut++; k += (k * __builtin_popcountll(left) + tested - 1) / tested; } else rcFull++;
						if (k > 16) k = 16; un[i] = true; lt[i] = ft[jr] + OV::al[ATT][cAtt] * OL6::LK[k]; lc[i] = OL6::LK[k]; const u32 x = OV::cl(OV::at(E, jr, a1, a2, cAtt, k)), y = OV::cl(OV::at(E, jr, b1_, b2_, !cAtt, k)); cpn[i] = isOR ? x : y; cdn[i] = isOR ? y : x; bk = min(bk, x); } } }
			NPS(11)
			if (cv[i] != 2) leafpd(cv[i], !isOR, cok[i], cpn[i], cdn[i]);
			if (un[i]){ OL6::Lf f; f.t = lt[i]; f.c = lc[i]; storeG(bkt[i], ca[i], cb[i], OL6::pack(f), cin[i] ? cin[i] : 1, 1, cin[i] ? 126u : 62u, true); ul[nl++] = i; } else storeG(bkt[i], ca[i], cb[i], cpn[i], cdn[i], 1, 0, true);
			NPS(12)
			if (!sel(i)) return done(); } }
	u64 work = 1;
	while (true){
		if (pr.ver != OL6::ver){ OV::refresh(pr); NPC(4, nl); if (nl) OV::vals(pr, lt, lc, ord, ul, nl, cpn, cdn); NPS(13) }   // 重みが変わったので、まだ展開していない子の値を作り直す
		const u32 *S = isOR ? cpn : cdn, *O = isOR ? cdn : cpn; u64 so = 0, k1 = (u64)(INF + 1) << 8, k2 = k1;              // S = 親が選ぶ側(最小)、O = もう一方(和)。k1・k2 = いちばん小さい値と 2 番目(値 × 256 + 番号)
		for (int i = 0; i < n; i++){ u64 x = (u64)S[i] << 8 | (u64)i; asm("" : "+r"(x)); so += O[i]; const u64 hi = x < k1 ? k1 : x; k1 = x < k1 ? x : k1; k2 = hi < k2 ? hi : k2; }
		int best = (int)(k1 & 255); const u32 b1 = (u32)(k1 >> 8), b2 = (u32)(k2 >> 8);
		if (b1 == b2 && b1 < INF && TIE){ int bs = -1; for (int i = 0; i < n; i++) if (S[i] == b1){ const int x = K2::score(me, you, ord[i]); if (x > bs){ bs = x; best = i; } } NPC(7, 1); }   // 同じ値の子が並んだら、点数の大きい子(midF の並び順と同じ)
		const u32 vs = sat(b1), vo = !b1 ? INF : (u32)min<u64>(so, INF - 1); opn = isOR ? vs : vo; odn = isOR ? vo : vs;
		if (opn >= thpn || odn >= thdn || aborted) break;
		const u32 ths = isOR ? thpn : thdn, tho = isOR ? thdn : thpn, e2 = b2 > INF ? INF : b2, eps = sat((u64)e2 + e2 / 4 + 1); const u64 So = so - O[best]; const u32 cs = min(ths, eps), co = max(O[best] + 1, tho > So ? sat((u64)tho - So) : 0u);
		if (cv[best] == 9){ mk(best); const u64 ow = wYA[best] & cmvA[best]; cok[best] = (ow ? ow : cmvA[best]) & ~(wYA[best] >> 16); cv[best] = 2; }   // 表に未決として入っている子は、入れたときに終端判定が「未定」だった
		const u64 ab0 = abnodes, la0 = VC::laEv; u64 xk = cok[best], xn = 0; u32 xd = 0; bool xt = true;
#ifdef K6_BUG
		if (un[best] ? (st % 7 == 3) : (st % 7 == 5)){ auto rot = [](u32 x){ return ((x << 1) | (x >> 15)) & 0xffffu; }; cin[best] = un[best] ? rot(cin[best] & 0xffff) | rot(cin[best] >> 16) << 16 : rot(cin[best]); }   // 試験用: わざと 1 列ずらす
#endif
		if (ru && cin[best]){ if (un[best]){ const u64 U = repc(cin[best]), N = repc(cin[best] >> 16); xn = xk & U; xt = !(LZM && cin[best] >> 16); xd = colOf(xk & ~(U | N)); xk &= U | N; } else { xd = cin[best]; xk &= ~repc(xd); } }
		NPC(1, 1); NPS(14)
		const u32 w = midG(you, cyou[best], xk, !isOR, isOR ? cs : co, isOR ? co : cs, cpn[best], cdn[best], ca[best], cb[best], xn, xd, xt); cin[best] = ru ? outDead : 0;
#ifdef NPROF
		npLast = __rdtsc();
#endif
		if (un[best]){ un[best] = false; int j = 0; while (ul[j] != best) j++; ul[j] = ul[--nl]; OL6::Lf f; f.t = lt[best]; f.c = lc[best]; if (st + 1 >= LEAFAB && (!cpn[best] || !cdn[best])) OL6::learn(isOR ? cyou[best] : you, isOR ? you : cyou[best], st + 1, cAtt, f, cpn[best] == 0, 0.24 * (double)(abnodes - ab0) + (double)(VC::laEv - la0)); }   // αβ で答えが出た子から学ぶ
		work += w;
		storeG(bkt[best], ca[best], cb[best], cpn[best], cdn[best], w, cin[best] << 8, false); NPS(15)
	}
	if (ru){ for (int i = 0; i < n; i++) if (sel(i) >= INF) dd |= 1u << (ord[i] & 15); outDead = dd; }
	NPS(14)
	return sat(work);
}
// ---- ここまで K6_証明数の理論/m_k6_fast.hpp ----
// ======== ここまで m_k2_pn2.hpp ========
static void init(int bits){ TTBITS = bits; TT = (E*)calloc(1ull << TTBITS, sizeof(E)); mask = (1ull << TTBITS) - 1; VC2::init(); if (!AB2W::TT){ AB2W::LK2 = 40; AB2W::JFROM = 52; AB2W::init(AB2BITS); } }
static void clear(){ memset(TT, 0, (1ull << TTBITS) * sizeof(E)); }
// 攻め側 att が勝つか: 1 証明, 0 反証, -1 打ち切り
static int prove(u64 me, u64 you, int att, u64 limit){
	ATT = QATT = att; aborted = false; nodeLimit = limit; { static thread_local int last = -1; if (att != last){ if (AB2::TT) AB2::clear(); AB2W::clear(); last = att; } }   // K2: αβ の表は攻め側ごと
	int stones = __builtin_popcountll(me | you); bool isOR = ((stones & 1) == att);
	u64 ok = 0; int v = lastDone(you) ? -1 : term(me, you, ok); // Z5 修正
	if (v != 2){ bool aw = isOR ? v == 1 : v == -1; return aw ? 1 : 0; }
	if (VC::on && (isOR ? (VC::on & 1) : (VC::on & 2)) && VC::win(me, you)) return isOR ? 1 : 0; // P1: 根の VCF
	{ int lv = LEAF::eval(me, you, att); if (lv != 2){ bool aw = isOR ? lv == 1 : lv == -1; return aw ? 1 : 0; } }
	{ const bool meB = !(stones & 1); NOCAN = NCMODE && symBreaks(meB ? me : you, meB ? you : me); }   // K6: 正規化を省いてよい根か
	u64 a, b; canon(me, you, a, b);
	u32 pn = 1, dn = 1;
	if (lookup(a, b, pn, dn)){ if (pn == 0) return 1; if (dn == 0) return 0; }
	if (OL6::ON) OL6::start(isOR ? me : you, isOR ? you : me, att);
	const bool useG = GM && fastOK() && OL6::ON && OL6::CW && OL6::SF == 1 && !PASS; if (useG) OV::prep();
	while (true){
		u32 w = useG ? midG(me, you, ok, isOR, INF, INF, pn, dn, a, b) : fastOK() ? midF(me, you, ok, isOR, INF, INF, pn, dn, a, b) : mid(me, you, ok, isOR, INF, INF, pn, dn);
		store(a, b, pn, dn, w);
		if (pn == 0) return 1; if (dn == 0) return 0; if (aborted){ rootVals(me, you, ok, isOR); return -1; }
	}
}
}

// K2: 設定の文字列 "項目=値,項目=値,..."(実行時に変えられる)。無い項目は既定のまま
static void k2_cfg(const char* p){ if (!p) return; stringstream ss(p); string t; while (getline(ss, t, ',')){ const size_t e = t.find('='); if (e == string::npos) continue; const string k = t.substr(0, e); const double v = atof(t.c_str() + e + 1);
	if (k == "leafab") PN::LEAFAB = (int)v; else if (k == "abbud") PN::ABBUD = (u64)v; else if (k == "erpn") ERPN = (int)v; else if (k == "fplv") FPLV = (int)v; else if (k == "j1") J1 = (int)v; else if (k == "e10") K1F::g_e10 = (int)v; else if (k == "p2") K1F::g_p2 = (int)v; else if (k == "vl") K1F::g_vl = (int)v; else if (k == "ab") K1F::g_ab = (int)v; else if (k == "rt") K1F::g_rt = (int)v;
	else if (k == "flo"){ AB2::FLO = AB2W::FLO = (int)v; } else if (k == "fhi"){ AB2::FHI = (int)v; } else if (k == "wfhi") AB2W::FHI = (int)v; else if (k == "flv"){ AB2::FLV = AB2W::FLV = (int)v; } else if (k == "jf"){ AB2::JFROM = AB2W::JFROM = (int)v; } else if (k == "lk2"){ AB2::LK2 = AB2W::LK2 = (int)v; }
	else if (k == "ls") AB2W::LSORD = v != 0; else if (k == "lsto") AB2W::LSTO = (int)v; else if (k == "utt") AB2W::UTT = (int)v; else if (k == "whi") AB2W::WHI = (int)v; else if (k == "wlo") AB2W::WLO = (int)v; else if (k == "db"){ if ((int)v != AB2W::DBB) AB2W::whyTable((int)v); }
	else if (k == "vbud") VC2::BUD = (long long)v; else if (k == "pbud") VC2::BUDP = (long long)v; else if (k == "ttb"){ PN::TTBITS = (int)v; PN::mask = (1ull << PN::TTBITS) - 1; } else if (PN::cfg2(k.c_str(), v)) {} else { fprintf(stderr, "k2_cfg: 知らない項目 %s\n", k.c_str()); exit(2); } } }
#define HAVE_CLEAR
#ifdef K2_ABST
#define HAVE_REPORT
static void k2_report(){ using namespace PN; printf("αβ の時間 %.2f 秒\n", stT); printf("パスの連続リーチ: 無い %llu ある %llu(調べた %llu、打ち切り %llu)。無いのに孫で成立: d⁺ なし %llu/%llu、d⁺ あり %llu/%llu\n", psNo, psYes, VC2::callsP, VC2::abP, psW[0], psT[0], psW[1], psT[1]); printf("孫 %.2fM: 連続リーチで駄目 %.3f、定理で良い %.4f、定理で駄目 %.4f\n", gT / 1e6, double(gV) / gT, double(gG) / gT, double(gD) / gT); { const char* nm[5] = {"候補なし","表で成立","表で不成立","探して成立","探して不成立"}; double t = 0; for (int i = 0; i < 5; i++) t += VC2::vS[i]; for (int i = 0; i < 5; i++) printf("  連続リーチ %s: %.3f 節点/回 %.2f\n", nm[i], VC2::vS[i] / t, double(VC2::vN[i]) / max(1.0, (double)VC2::vS[i])); printf("  候補の数:"); for (int i = 0; i < 12; i++) printf(" %d:%.3f", i, VC2::vC[i] / t); printf("\n  節点数:"); for (int i = 1; i < 16; i++) printf(" %d:%.3f", i, VC2::vD[i] / t); puts(""); }
	for (int k = 0; k < 24; k++) if (stF[k] + stS[k]) printf("石 %d: 解けた %llu 回 節点 %.2fM / 打ち切り %llu 回 節点 %.2fM\n", k + 36, stS[k], stSn[k] / 1e6, stF[k], stFn[k] / 1e6);
	for (int k = 0; k < 18; k++) if (stH[k]) printf("節点 2^%d〜: %llu 回 計 %.2fM\n", k, stH[k], stHn[k] / 1e6); }
#endif
#ifdef K2_CHECK
#define HAVE_REPORT
static void k2_report(){ printf("照合: 定理 %llu 回(当たり %llu)食い違い %llu / 連続リーチ %llu 回 食い違い %llu(打ち切りのため比べず %llu)\n", chkJ, chkJhit, chkJbad, chkV, chkVbad, chkVab); }
#endif
static void k2_clear(){ VC2::clear(); if (AB2::TT) AB2::clear(); AB2::clearHist(); AB2W::clear(); AB2W::clearHist(); memset(PN::abFail, 0, sizeof PN::abFail); OL6::rAtt = -1; VC2::calls = VC2::hits = VC2::aborts = VC2::nodesTot = 0; }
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
static thread_local bool g_refAtlas = false;
static Res solve_ab(u64 me, u64 you, u64 lim){
	if (lastDone(you)){ int st0 = __builtin_popcountll(me | you); return { (st0 & 1) ? 1 : -1, 0, 0, true }; } // Z5 修正: 直前の手で終局済み
	AB::clear(); AB::useAtlas = g_refAtlas && ATLAS; AB::nodes = 0; AB::nodeLimit = lim; AB::aborted = false;
	auto t0 = chrono::steady_clock::now(); int v = AB::solve(me, you, -1, 1);
	double t = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
	int st = __builtin_popcountll(me | you); if (st & 1) v = -v;
	return { v, t, AB::nodes, !AB::aborted };
}
// 2 つの問い(手番側が勝つか / 相手が勝つか)を予算倍々で交互に進める。置換表は共有し、一方の証明は他方の反証に使う
static thread_local int g_guess = 0; static thread_local double g_tlim = 280;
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
// ================= 合成 v2 の始め方 =================
#define k2v3_init k2v2_init
static void k2v2_init(int ttbits, const char* cfg = nullptr){
	for (const char* v : {"ZS_CF","ZS_DRMAX","ZS_DLVL","ZS_DLIM","ZS_CFDPRE","ZS_LAZY","ZS_CFNEC","ZS_DNEC","ZS_NOSTORELEAF","ZS_INIT","ZS_REFATLAS","P1_LA","P1_NMV","P1_CFG","P1_VCFBUD","P1_VCFTB","P1_VCFTIME","P1_VCT","P1_ABVCF"}) _putenv((string(v) + "=").c_str());   // 環境からの混入を防ぐ(本番の c_t_leaf.cpp と同じ)
	_putenv("ZS_D=1"); _putenv("ZS_DFROM=21"); _putenv("P1_VCF=3");
	static thread_local bool done = false; if (!done){ done = true; init_lines(); for (int l = 0; l < LINES_NUM; l++) for (int c = 0; c < 64; c++) if (LINES[l] >> c & 1) CL[c][NCL[c]++] = LINES[l]; }
	init_sym(); CFL::init(); LEAF::init(); VC::init(); VT::init(); PN::DLZ = PN::ABLZ = 1; ERULE = 44; ER1 = 1; ERPN = 22; ABD = 0; LEAF::Don = 0; VC::la = 1; PN::LEAFAB = 40; PN::ABBUD = 200000; PN::init(ttbits); k2_cfg(cfg); }

} // namespace solver_v3
// 中だけで使う名前を、外に残さない
#undef AB2WAY
#undef AB_FAST
#undef CNT
#undef HAVE_CLEAR
#undef HAVE_REPORT
#undef K2LVAL
#undef K2_NEWAB
#undef K2_OVER
#undef K4BUG
#undef NPC
#undef NPD
#undef NPS
#undef P1_ABTT
#undef VC2BB
#undef k2v3_init

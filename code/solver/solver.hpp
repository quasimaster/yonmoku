#pragma once
// =============================================================================
//  solver.hpp : 読み切りの探索器(合成 v3)の呼び出し口
//
//  合成 v3 は「決めた側が勝てるか」だけを、終局まで読んで答える探索器(v3_threads.hpp)。評価関数は使わない。
//  ここでは、それを 2 回まで使って、勝ち・引き分け・負けを決める。使い方:
//    1. solver::init(判定表のフォルダ, &err)   プログラムの初めに 1 回(init_lines() の後、対局のスレッドを作る前)
//    2. solver::wdl(盤, 先に聞く側, 上限)       手番の側から見て WIN / DRAW / LOSE。読んだ局面の数が上限を超えたら UNKNOWN
//    3. 1 局ごとに solver::reset() で表を空にする。前の局の続きで読むと、上限を超えるかどうかが、局を打つ順番で変わりうるため
//    打つ手まで選ぶ関数は solver_move.hpp にある(ai_player_pvs_inc_id2.hpp の move() が使う)。
//  どの関数も、いくつものスレッドから同時に呼んでよい(状態はスレッドごとに別。判定表だけを全スレッドで共有する)。
//
//  使っている定理は、Lean で検証済みのものだけ(CONFIG)。上限を時計ではなく局面の数で決めるので、答えは機械の速さや混み具合に左右されない。
//  AVX2 が要る(-march=native)。使うプログラムは、ai_player_pvs_inc_id2.hpp より前に USE_SOLVER を 1 にする。
// =============================================================================
#include "v3_threads.hpp"
#include <string>
#include <utility>

namespace solver
{
enum { LOSE = -1, DRAW = 0, WIN = 1, UNKNOWN = 2 };

static const char* const NAME = "v3";                         // 高速版の設定ファイルの solver の行に書く名前
static const char* const SOURCE_SHA256 = "dc3604f4b5779e61";   // 元の c_t_y48_v3.hpp の照合値の先頭 16 桁
// 設定。e10・vl・ab・p2・rt = 0: Lean で検証していない定理を使わない / why = 0: 理由つきの表を使わない / ttb: 置換表の件数(2 の指数)
#ifndef SOLVER_WHY
#define SOLVER_WHY 0
#endif
static const int TTB = 18;
static const char* const CONFIG = SOLVER_WHY ? "e10=0,vl=0,ab=0,p2=0,rt=0,why=1" : "e10=0,vl=0,ab=0,p2=0,rt=0,why=0";
// 1 手番で読んでよい局面の数。いままでの読みも読み切りになる手番(標準の段階表なら 35 手目〜)と、強さの計測の勝敗の判定で使う。
// 答えが分かっている 140 万局面(35 手目〜)で、いちばん重いものが 2,600 万。だから、これを超えることはまず無い
static const unsigned long long LIMIT_FULL = 100000000ull;
// 打つ手を決めるとき(solver_move.hpp)に、LIMIT_FULL の代わりに使う値。35 手目より前から全読みにすると 1 億では足りない局面があり、足りないと 1 手に何時間もかかる読みに戻る。
// 自己対戦(devui/cpp/selfplay.cpp)と Web 版(web/engine_api2.cpp)が、対局の前に大きくする。表の大きさは決まっているので、大きくしてもメモリは増えない
inline unsigned long long limit_full = LIMIT_FULL;

inline thread_local unsigned long long budget = LIMIT_FULL;   // いまの手番の上限
inline thread_local unsigned long long used = 0;              // いまの手番で読んだ局面の数
inline thread_local unsigned long long n_unknown = 0;         // 上限を超えた回数(計測用)

// 記録の見出しに書く文字
inline std::string describe()
{
	return std::string(NAME) + " sha256=" + SOURCE_SHA256 + " " + CONFIG + ",ttb=" + std::to_string(TTB) + " limit_full=" + std::to_string(limit_full);
}

inline bool init(const std::string& dir, std::string* err)
{
	if (solver_v3::ATLAS) return true;
	try { solver_v3::ATLAS = new solver_v3::earlier::CompactAtlas((dir + "/atlas_canonical_compact_e8.bin").c_str()); }
	catch (const std::exception& e) { *err = std::string("読み切りの探索器の判定表を読めません: ") + e.what(); return false; }
	return true;
}

// このスレッドの準備(初めの 1 回だけ)
inline void ready()
{
	static thread_local bool done = false;
	if (done) return;
	done = true;
	solver_v3::k2v2_init(TTB, CONFIG);
	if (!solver_v3::PN::WHYAB)
	{
		solver_v3::AB2::init(solver_v3::PN::AB2BITS);   // 理由つきの表を使わないときの αβ の置換表(1 MB)
		solver_v3::AB2W::whyTable(0);                   // 使わない表はいちばん小さくする(聞く側を替えるたびに空にする手間を減らす)
		solver_v3::AB2W::BB = 0;
	}
}

// このスレッドの表を空にする
inline void reset()
{
	ready();
	solver_v3::PN::clear();
	solver_v3::k2_clear();
}

// side(0 = 先手、1 = 後手)が勝てるか: 1 / 0 / UNKNOWN。me = 手番の側の石
inline int wins(unsigned long long me, unsigned long long you, int side)
{
	if (used >= budget) return UNKNOWN;
	ready();
	solver_v3::PN::nodes = solver_v3::PN::abnodes = 0;
	solver_v3::g_limit = budget - used;
	const int r = solver_v3::PN::prove(me, you, side, ~0ull >> 1);
	const unsigned long long n = solver_v3::PN::nodes + solver_v3::PN::abnodes;
	used += n;
#ifdef BENCH
	g_node_count += (long long)n;
#endif
	return r < 0 ? UNKNOWN : r;   // 途中でやめても、表に「決まった」と書いてある局面は正しい(次の手番で続きから読める)
}

// 手番の側から見た勝ち・引き分け・負け。me_first: 手番の側が勝つかを先に聞く(当たれば 1 回で済む)
inline int wdl(const Board& b, bool me_first, unsigned long long limit)
{
	budget = limit;
	used = 0;
	const int own = 1 - b.turn() % 2;   // 手番の側(0 = 先手、1 = 後手)
	const int a = wins(b.Me, b.You, me_first ? own : 1 - own);
	if (a == UNKNOWN) { n_unknown++; return UNKNOWN; }
	if (a) return me_first ? WIN : LOSE;
	const int c = wins(b.Me, b.You, me_first ? 1 - own : own);
	if (c == UNKNOWN) { n_unknown++; return UNKNOWN; }
	return !c ? DRAW : me_first ? LOSE : WIN;
}
} // namespace solver

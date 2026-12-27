// =============================================================================
//  rating_match.cpp
//
//  レーティング計測用の対局プログラム。2 つのモデル A / B を、unique_opening の全初期局面
//  (最初の 4 手(--open-moves で 3 手・5 手なども選べる)・重複なし)から先後 1 局ずつ打たせ、1 局ごとの結果を CSV に追記する。
//  複数の組を 1 回の実行でまとめて打てる(--pair)。
//  通常は Rating/rate.py から呼ばれる。使い方・記録形式は Rating/README.md。
//
//  ■ match_weights.cpp との違い(探索部・評価関数・盤面は match_weights の plane 対戦と同じヘッダ)
//    - 読み深さ: 全読みを始める手(--solve-turn。既定 35 手目。以下 S 手目)より前は level(既定 8)手読み、S 手目は全読み(深さ 33)。
//    - 打ち切り: S 手目を打った側の全読みの最善値で勝敗を確定し、それ以降は打たない。
//    - 全読みの速さ: S 手目以降の全読みだけ、最終盤の定理(45 手目以降。endgame_rules.hpp)と判定表(57 手目以降。endgame_table.hpp。
//      weights/endgame/ から読む)で勝敗が確定した局面を打ち切る。どちらも勝敗は厳密なので、判定は使わないときと同じ。
//      S 手目より前の手では使わないので、モデルの打つ手も同じ(記録のヘッダの solve_endgame=rules45+table57 がその印。
//      印のない、これを入れる前の記録にも続きを追記してよい)。
//      S = 35 なら、34 手打った時点で空きは 30 マス(S は 31 以上なので、多くても 34 マス)。深さ 33 なら探索の末端はすべて決着局面になり、評価関数は呼ばれない
//      (勝ち = INF - turn / ±EG_WIN、満局 = 0)。したがって判定は両モデルの評価関数に依存しない。
//    - 評価関数: 常に plane 対戦用の探索部(ai_player_pvs_inc_id2.hpp)を使う。
//      plane の重み(*.bin)は EvalFnPlane、棒の表がある重み(*.stick)は EvalFnStick、それ以外(weights/alpha, weights/core)は EvalFnCore3(main_core3 と同じ)。
//      ランダム打ち(random8)は rate.py が weights/plane/ver0_0_zero.bin(重みが全部 0)を渡す。
//      高速版(weights/fast/*.fast)は、元のモデルの重みに枝刈り(forward_prune.hpp)を加え、level より depth_plus 手深く読む(負なら浅く)。
//      S 手目以降の全読みでは枝刈りを使わないので、勝敗の判定はほかのモデルと同じく厳密。
//    - 乱数: 1 局ごとに (定跡番号, 先後) からシードを決める。AI も 1 局ごとに作り直す(置換表も新規)。
//      このため各局の結果はスレッド数や再開の有無に依存しない。
//    - 再開: --out の CSV に結果が 1 局ずつ追記される。同じ引数で再実行すると、記録済みの局を飛ばして続きから打つ。
//      ヘッダ(# で始まる行)の条件が今回の引数と違う場合は混ぜずにエラー終了する。
//
//  ■ 使い方
//    rating_match <A> <B> --out <結果.csv> [--threads N] [--level 8] [--solve-turn 35] [--open-moves 4] [--limit K] [--verify]
//    rating_match --pair <A> <B> <結果.csv> [--pair ...] [--threads N] ...
//      --pair     : 1 組分の指定。複数書くと、書いた順に全組の局を 1 つの列に並べ、空いたスレッドが先頭から打つ。
//                   前の組の長い局が残っていても、ほかのスレッドは次の組へ進む(組の終わりを待たない)
//      <A> <B>    : 重みファイル(weights/plane/*.bin, weights/release/plane_US_stick/*.stick, weights/core/*.txt, weights/alpha/*.txt, weights/fast/*.fast)
//      --threads  : 並列数(省略時 1)
//      --level    : S 手目より前の読み手数(省略時 8)
//      --solve-turn S : 全読みを始めて勝敗を確定する手(1 始まり。省略時 35、31〜60)
//      --open-moves N : 最初の N 手までの初期局面を使う(省略時 4。unique_opening/unique_openings_N.txt。3 手 = 321 通り、4 手 = 2,925 通り、5 手 = 19,421 通り)
//      --limit    : 先頭 K 個の初期局面だけ使う(試運転用。条件に含まれるので本番の CSV とは混ざらない)
//      --solver v3 : S 手目の勝敗を、全読みではなく読み切りの探索器(solver/solver.hpp の合成 v3)で決める。勝敗は同じで、速い。
//                   すぐ勝てる手があるとき(盤上の決着)と、読んだ局面の数が上限を超えたときは、いままでどおり。記録のヘッダの solve_endgame に設定を書く
//      --verify   : 検証用。S 手目で止めずに最後まで全読みで打ち、実際の勝敗も記録する
//      --progress-base N --progress-total M : 途中経過の表示用(rate.py が渡す)。ここに渡さなかった記録済みの組の
//                   局数 N と、それも含めた全体の局数 M。省略時は渡した組だけで数える。結果には影響しない
//
//  ■ CSV の列(# 行の後の 1 行目が列名)
//    opening,side,result,how,end_turn,solve_value,actual,sec,nodes
//      opening     : 初期局面の番号(unique_openings_N.txt の並び、0 始まり)
//      side        : 0 = A が先手 / 1 = B が先手
//      result      : A から見た結果。A = A 勝ち / B = B 勝ち / D = 引き分け / E = 判定不能(全読みにならなかった)
//      how         : end = 盤上で決着 / solve = S 手目の全読みで判定
//      end_turn    : 決着した手数(end のとき)、または全読みした手数(solve のとき)
//      solve_value : 全読みの最善値(S 手目を打った側から見た値)。end のときは空
//      actual      : --verify のときの実際の結果(A/B/D)。それ以外は空
//      sec / nodes : その局にかかった時間 / 探索ノード数(-DBENCH のときだけ数える)
//
//  ビルド(rate.py が自動で行う):
//    g++ -std=c++17 -O3 -march=native -ffp-contract=off -DBENCH -static code/rating_match.cpp -o Rating/bin/rating_match.exe
// =============================================================================
#ifndef USE_ASSERT
#define NDEBUG
#endif

#ifndef USE_ENDGAME_R2
#define USE_ENDGAME_R2 1
#endif
#ifndef USE_ENDGAME_CUT
#define USE_ENDGAME_CUT 1
#endif
#ifndef SOLVE_DEPTH
#define SOLVE_DEPTH 33     // 全読みの深さ(ルートの 1 手 + 33)。S 手目の残り 64 - S 手を覆う(S >= 31)
#endif

// 探索内の乱数をスレッドローカルな生成器へ差し替える(match_weights.cpp と同じ仕組み)
#define AI_RNG g_match_rng

#include "common.hpp"
inline thread_local mt19937 g_match_rng;

// 全読みして勝敗を確定する手数(1 始まり。--solve-turn)。対局を始める前に決め、途中では変えない
static int g_solve_turn = 35;

// --verify のとき g_solve_turn 手目で止めずに最後まで打つ(g_solve_turn 手目以降の読み深さは常に全読み)
static bool g_verify = false;

// 全読みの手(g_solve_turn 手目以降)を読んでいる間だけ、最終盤の定理(endgame_rules.hpp。45 手目以降)と
// 判定表(endgame_table.hpp。57 手目以降)で勝敗が確定した局面を打ち切る。どちらも勝敗は厳密なので判定は変わらず、全読みが速くなる。
// それより前の手(level 手読み)では使わない。モデルの打つ手は以前のプログラムと同じで、記録済みの対局と混ぜられる。
// 1 局は 1 つのスレッドで打つので、スレッドごとの変数にして play_one が手ごとに切り替える。
inline thread_local bool g_eg_solving = false;
#define USE_ENDGAME_RULES 1
#define ENDGAME_RULES_MIN_TURN (g_eg_solving ? 45 : 1000)
#define USE_ENDGAME_TABLE 2
#define EG_TABLE_ON (g_eg_solving)
static const char* const ENDGAME_TABLES = "weights/endgame";   // 判定表のフォルダ(約 84 MB)
static const char* const SOLVE_ENDGAME = "solve_endgame=rules45+table57";   // 記録のヘッダに書く印

// 読み切りの探索器。AVX2 が使えるビルドのときだけ入れる。使うのは、--solver v3 を付けたときと、設定に solver の行がある高速版だけ
#ifndef USE_SOLVER
#if defined(__AVX2__) && defined(__FMA__)
#define USE_SOLVER 1
#else
#define USE_SOLVER 0
#endif
#endif
static bool g_solve_by_solver = false;   // --solver v3

#include "board.hpp"
#include "player.hpp"
#include "game.hpp"
#include "tt.hpp"
#include "board_inc.hpp"
#include "ai_player_pvs_inc_id.hpp"
#include "evaluate_core.hpp"

// 読み深さ: g_solve_turn 手目以降は全読み、それより前は level 手読み(ルートの 1 手 + level - 1)
#undef YON_DEPTH_TARGET
#define YON_DEPTH_TARGET(turn, level) ((turn) >= g_solve_turn ? SOLVE_DEPTH : (level) - 1)
#include "tt2.hpp"
#include "board_inc2.hpp"
#include "ai_player_pvs_inc_id2.hpp"
#include "evaluate_stick.hpp"
#include "fast_model.hpp"
#include <cerrno>
#include <thread>
#include <mutex>
#include <atomic>
#include <set>
#include <filesystem>
#include <memory>
#include <functional>

// 指定できる手数の範囲。下限は、全読みの深さ(SOLVE_DEPTH)が残りの手を全部覆える手
static const int SOLVE_TURN_MIN = 31, SOLVE_TURN_MAX = 60;
static_assert(SOLVE_DEPTH >= BOARD_SIZE - SOLVE_TURN_MIN, "SOLVE_DEPTH must cover all remaining moves");

// 探索の型。評価関数ごとに分ける(1 つの型にまとめると、探索が plane 用の速い計算を使えない)
using AI2Plane = AIPlayerPVSIncID2<EvalFnPlane>;            // plane の重み
using AI2Stick = AIPlayerPVSIncID2<EvalFnStick>;            // plane_US_stick の重み
using AI2Core = AIPlayerPVSIncID2<EvalFnCore3>;             // core / alpha の重み
using AI2Fast = AIPlayerPVSIncID2<EvalFnPlane, true>;       // 高速版(weights/fast/*.fast)で、元のモデルが plane
using AI2FastCore = AIPlayerPVSIncID2<EvalFnCore3, true>;   // 同じく core / alpha

#ifdef _WIN32
// 出力を UTF-8 で表示する(match_weights.cpp と同じ)
extern "C" __declspec(dllimport) unsigned int __stdcall GetConsoleOutputCP(void);
extern "C" __declspec(dllimport) int __stdcall SetConsoleOutputCP(unsigned int cp);
extern "C" __declspec(dllimport) int __stdcall SetConsoleCtrlHandler(int (__stdcall *handler)(unsigned long), int add);
static unsigned int g_orig_console_cp = 0;
static void restore_console_cp() { if(g_orig_console_cp) SetConsoleOutputCP(g_orig_console_cp); }
static int __stdcall on_console_ctrl(unsigned long) { fflush(stdout); restore_console_cp(); return 0; }
static void use_utf8_console()
{
	const unsigned int cp = GetConsoleOutputCP();
	if(cp == 0 || cp == 65001u) return;
	if(!SetConsoleOutputCP(65001u)) return;
	g_orig_console_cp = cp;
	atexit(restore_console_cp);
	SetConsoleCtrlHandler(on_console_ctrl, 1);
}
#else
static void use_utf8_console() {}
#endif

// 定跡のファイル(最初の n 手までの初期局面。unique_opening/gen_unique_openings.cpp で作ったもの)
static string openings_path(int n) { return "unique_opening/unique_openings_" + to_string(n) + ".txt"; }
static const unsigned SEED_BASE = 5489u;

// 定跡の読み込み(match_weights.cpp の load_openings と同じ)
static vector<vector<pair<int, int> > > load_openings(const string& rel_path)
{
	static const char* prefix[] = {"", "../", "../../"};
	ifstream ifs;
	string used;
	for(const char* p : prefix)
	{
		used = string(p) + rel_path;
		ifs.open(used);
		if(ifs) break;
		ifs.clear();
	}
	if(!ifs) { cerr << "openings file not found: " << rel_path << endl; return {}; }

	vector<vector<pair<int, int> > > openings;
	string line;
	while(getline(ifs, line))
	{
		size_t head = line.find_first_not_of(" \t");
		if(head == string::npos || line.compare(head, 2, "{{") != 0) continue;
		vector<int> nums;
		for(size_t i = head; i < line.size(); )
		{
			if(isdigit((unsigned char)line[i]))
			{
				int v = 0;
				while(i < line.size() && isdigit((unsigned char)line[i])) v = v * 10 + (line[i++] - '0');
				nums.push_back(v);
			}
			else i++;
		}
		if(nums.empty() || nums.size() % 2 != 0) continue;
		vector<pair<int, int> > op;
		bool ok = true;
		for(size_t i = 0; i < nums.size(); i += 2)
		{
			if(nums[i] < 0 || nums[i] >= SIZE || nums[i + 1] < 0 || nums[i + 1] >= SIZE) { ok = false; break; }
			op.emplace_back(nums[i], nums[i + 1]);
		}
		if(!ok) continue;
		openings.push_back(move(op));
	}
	return openings;
}

// 1 つのモデル
struct Model
{
	string spec;                          // 引数で渡されたパス
	const EvalWeightsCore2* w2 = nullptr; // 3 つのうち、このモデルが使う重みだけが非 nullptr(高速版なら元のモデルの重み): core / alpha
	const PlaneWeights* pw = nullptr;     // plane
	const StickWeights* sw = nullptr;     // plane_US_stick
	EvalWeightsCore2 slot2;               // 重みの置き場所
	PlaneWeights plane;
	StickWeights stick;
	bool is_fast = false;                 // 高速版か
	FastModel fast;

	const string& name() const { return is_fast ? fast.name : pw ? pw->name : sw ? sw->name : w2->base.name; }
	string kind() const
	{
		string k = pw ? "plane" : sw ? "stick" : "core3";
		if(is_fast) k += " fast[" + fast.settings_str() + "]";
#if USE_SOLVER
		if(fast.solver.from) k += " solver[" + solver::describe() + "]";
#endif
		return k;
	}
};

// ファイルの先頭が "YONPLANE" なら plane の重み
static bool is_plane_file(const string& path)
{
	FILE* fp = fopen(path.c_str(), "rb");
	if(!fp) return false;
	char magic[8];
	const bool r = fread(magic, 1, 8, fp) == 8 && memcmp(magic, "YONPLANE", 8) == 0;
	fclose(fp);
	return r;
}

static void prepare(const string& spec, Model& m)
{
	m.spec = spec;
	FILE* fp = fopen(spec.c_str(), "rb");
	if(!fp) { cerr << "重みファイルが開けません: " << spec << endl; exit(1); }
	fclose(fp);
	string err;
	bool ok;
	if(FastModel::is_fast_file(spec)) 
	{
		ok = m.fast.load(spec, m.plane, m.slot2, &err);
		m.is_fast = true;
		if(m.fast.is_plane()) m.pw = &m.plane; else m.w2 = &m.slot2;
	}
	else if(is_plane_file(spec)) { ok = m.plane.load(spec, &err); m.pw = &m.plane; }
	else if(StickWeights::is_file(spec)) { ok = m.stick.load(spec, &err); m.sw = &m.stick; }
	else                    { ok = m.slot2.load(spec, &err); m.w2 = &m.slot2; }
	if(!ok) { cerr << "weights error: " << err << endl; exit(1); }
}

static long long parse_positive(const char* s)
{
	char* end = nullptr;
	errno = 0;
	const long long v = strtoll(s, &end, 10);
	if(errno != 0 || end == s || *end != '\0' || v <= 0) return -1;
	return v;
}

// 1 局の結果
struct GameResult
{
	char result;        // A / B / D / E(A から見た結果)
	const char* how;    // end / solve
	int end_turn;
	bool has_value;
	int solve_value;
	char actual;        // --verify のときの実際の結果。無ければ 0
	double sec;
	long long nodes;
};

// 勝者の色 → A から見た結果
static char to_a_result(enum Color winner, int side)
{
	if(winner == Color::Draw) return 'D';
	const bool a_is_white = (side == 0);
	return ((winner == Color::White) == a_is_white) ? 'A' : 'B';
}

// 1 体の AI(モデルの種類によって探索の型が違う)
struct AnyAI
{
	shared_ptr<Player> ai;   // 作ったときの型で片付ける(Player のデストラクタは仮想ではない)
	function<void(Game*)> set_game;
	AnyAI(const Model& m, int level, bool sec)
	{
		const int lv = m.is_fast ? max(2, level + m.fast.depth_plus) : level;
		if(m.pw) m.is_fast ? make<AI2Fast>(m, lv, EvalFnPlane{m.pw}) : make<AI2Plane>(m, lv, EvalFnPlane{m.pw});
		else if(m.sw) make<AI2Stick>(m, lv, EvalFnStick{m.sw});
		else m.is_fast ? make<AI2FastCore>(m, lv, EvalFnCore3{m.w2, sec}) : make<AI2Core>(m, lv, EvalFnCore3{m.w2, sec});
	}
	Player* player() const { return ai.get(); }
private:
	template<class AIT, class EV> void make(const Model& m, const int level, const EV& ev)
	{
		const shared_ptr<AIT> p = make_shared<AIT>(level, ev);
		ai = p;
		set_game = [p = p.get()](Game* g) { p->set_game(g); };
		p->set_random(0);
		if(!m.is_fast) return;
		p->prune = &m.fast.prune;
#if USE_SOLVER
		p->solver_setting = &m.fast.solver;
#endif
	}
};

// 1 局打つ。side 0: A 先手 / side 1: B 先手
static GameResult play_one(const Model& A, const Model& B, int level, int opening_idx,
                           const vector<pair<int, int> >& book, int side)
{
	const Model& white = (side == 0) ? A : B;
	const Model& black = (side == 0) ? B : A;

	// 1 局ごとのシード(スレッド数や再開の有無に依存しない)
	seed_seq ss{SEED_BASE, (unsigned)opening_idx, (unsigned)side};
	g_match_rng.seed(ss);

#ifdef BENCH
	const long long n0 = g_node_count;
#endif
	const auto st = chrono::steady_clock::now();

	AnyAI p1(white, level, false), p2(black, level, true);
	Game game(p1.player(), p2.player(), false, book);
	p1.set_game(&game);
	p2.set_game(&game);

	GameResult g{};
	g.actual = 0;
	enum Color solved_winner = Color::Draw;
	bool solved = false;

#if USE_SOLVER
	if(g_solve_by_solver || A.fast.solver.from || B.fast.solver.from) solver::reset();   // 各局の結果が、局を打つ順番に依存しないように
#endif
	enum State ret = State::Continue;
	int turn = 0;   // 0 始まり。turn 手目を打つと turn + 1 手打ったことになる
	while(turn < BOARD_SIZE)
	{
		g_eg_solving = (turn + 1 >= g_solve_turn);   // これから打つ手(1 始まりで turn + 1 手目)が全読みか
#if USE_SOLVER
		// S 手目の勝敗を、読み切りの探索器で決める。すぐ勝てる手があれば盤上の決着になるので、いままでどおり打つ
		if(g_solve_by_solver && !solved && turn + 1 == g_solve_turn && !(game.board.valid_move() & Board::reach(game.board.Me)))
		{
			const int w = solver::wdl(game.board, solver::likely_win(game, g_solve_turn), solver::LIMIT_FULL);
			if(w != solver::UNKNOWN)
			{
				const enum Color mover = (g_solve_turn % 2 == 1) ? Color::White : Color::Black;
				const enum Color other = (mover == Color::White) ? Color::Black : Color::White;
				g.how = "solve";
				g.end_turn = g_solve_turn;
				g.has_value = true;
				g.solve_value = w * (INF - 100000);
				solved_winner = w == solver::WIN ? mover : w == solver::LOSE ? other : Color::Draw;
				g.result = to_a_result(solved_winner, side);
				solved = true;
				if(!g_verify) break;
			}
		}
#endif
		ret = game.move(turn);
		if(ret == State::End) break;
		turn++;
		if(turn == g_solve_turn && !solved)
		{
			// g_solve_turn 手目(1 始まり)を打った側の全読みの最善値を読む。
			// ai_player_pvs_inc_id2.hpp は最善値を、turn(1 始まり)が奇数なら evaluatesfir_tmp[(turn+1)/2]、
			// 偶数なら evaluatessec_tmp[turn/2] に記録する。
			const int t1 = g_solve_turn;
			const int v = (t1 % 2 == 1) ? game.evaluatesfir_tmp[(t1 + 1) / 2] : game.evaluatessec_tmp[t1 / 2];
			const enum Color mover = (t1 % 2 == 1) ? Color::White : Color::Black;
			const enum Color other = (mover == Color::White) ? Color::Black : Color::White;
			const int WIN_MIN = INF - 100000;   // 勝ちの値は INF - turn または EG_WIN = INF - 100000 以上
			g.how = "solve";
			g.end_turn = t1;
			g.has_value = (v != INF);
			g.solve_value = v;
			if(v != INF && v >= WIN_MIN)       { g.result = to_a_result(mover, side); solved_winner = mover; }
			else if(v != INF && v <= -WIN_MIN) { g.result = to_a_result(other, side); solved_winner = other; }
			else if(v == 0)                    { g.result = 'D'; solved_winner = Color::Draw; }
			else                               { g.result = 'E'; }
			solved = true;
			if(!g_verify) break;
		}
	}

	// 盤上で決着した(または --verify で最後まで打った)
	if(ret == State::End || turn >= BOARD_SIZE)
	{
		enum Color winner;
		if(ret == State::End) winner = (game.board.validate() == Color::Black) ? Color::White : Color::Black;
		else winner = Color::Draw;
		const char r = to_a_result(winner, side);
		if(solved) g.actual = r;
		else
		{
			g.result = r;
			g.how = "end";
			g.end_turn = (int)game.hand.size();
			g.has_value = false;
		}
	}
	(void)solved_winner;

	g_eg_solving = false;
	g.sec = chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - st).count() / 1e3;
#ifdef BENCH
	g.nodes = g_node_count - n0;
#else
	g.nodes = 0;
#endif
	return g;
}

// ---------------------------------------------------------------------------
// 結果 CSV(再開対応)
// ---------------------------------------------------------------------------
static const char* const CSV_COLUMNS = "opening,side,result,how,end_turn,solve_value,actual,sec,nodes";

// 既存の CSV を読み、記録済みの (opening, side) を返す。
// 末尾の書きかけの行(改行で終わっていない行)は切り捨てる。ヘッダが今回の条件と違えば false。
// legacy: 全読みに定理と判定表を使う前のヘッダ。勝敗は同じなので、その記録にも続きを追記してよい
static bool load_existing(const string& path, const vector<string>& header, const vector<string>& legacy, set<pair<int, int> >& done, string& err)
{
	namespace fs = std::filesystem;
	if(!fs::exists(path)) return true;

	string content;
	{
		ifstream ifs(path, ios::binary);
		content.assign(istreambuf_iterator<char>(ifs), istreambuf_iterator<char>());
	}
	if(!content.empty() && content.back() != '\n')
	{
		const size_t last_nl = content.find_last_of('\n');
		const size_t keep = (last_nl == string::npos) ? 0 : last_nl + 1;
		cerr << "書きかけの行を切り捨てます(" << content.size() - keep << " バイト)" << endl;
		content.resize(keep);
		fs::resize_file(path, keep);
	}
	if(content.empty()) return true;

	vector<string> lines;
	{
		size_t p = 0;
		while(p < content.size())
		{
			size_t q = content.find('\n', p);
			string l = content.substr(p, q - p);
			if(!l.empty() && l.back() == '\r') l.pop_back();
			lines.push_back(l);
			p = q + 1;
		}
	}
	// ヘッダの照合
	if(lines.size() < header.size() + 1) { err = "既存の CSV のヘッダが不完全です"; return false; }
	for(size_t i = 0; i < header.size(); i++)
	{
		if(lines[i] != header[i] && lines[i] != legacy[i])
		{
			err = "既存の CSV と条件が違います。\n  既存: " + lines[i] + "\n  今回: " + header[i];
			return false;
		}
	}
	if(lines[header.size()] != CSV_COLUMNS) { err = "既存の CSV の列名が違います"; return false; }
	for(size_t i = header.size() + 1; i < lines.size(); i++)
	{
		int op = -1, sd = -1;
		char res = 0;
		if(sscanf(lines[i].c_str(), "%d,%d,%c", &op, &sd, &res) != 3 || op < 0 || (sd != 0 && sd != 1))
		{
			err = "既存の CSV の " + to_string(i + 1) + " 行目が読めません: " + lines[i];
			return false;
		}
		if(!done.insert({op, sd}).second)
		{
			err = "既存の CSV に同じ局が 2 回あります: " + lines[i];
			return false;
		}
	}
	return true;
}

// 1 組分(モデル 2 つ・出力先・進み具合)
struct Pair
{
	string specA, specB, out;
	string label;               // 表示用。出力ファイル名の "__vs__" を " 対 " に変えたもの
	Model A, B;
	FILE* fp = nullptr;
	long long already = 0;      // 実行前に記録済みだった局数
	long long finished = 0;     // 記録済みの局数(今回打った分を含む)
	size_t remaining = 0;       // 今回打つ残りの局数
	long long cnt[3] = {};      // A / B / D(今回打った分)
	long long errors = 0;
};

int main(int argc, char** argv)
{
	use_utf8_console();
	const char* usage = "usage: rating_match <A> <B> --out <結果.csv> [--threads N] [--level 8] [--solve-turn 35] [--open-moves 4] [--limit K] [--solver v3] [--verify]\n"
	                    "       rating_match --pair <A> <B> <結果.csv> [--pair ...] [--threads N] ...\n";
	if(argc < 5) { cerr << usage; return 2; }

	vector<unique_ptr<Pair> > pairs;
	const auto add_pair = [&](const string& a, const string& b, const string& o)
	{
		pairs.emplace_back(new Pair);
		Pair& p = *pairs.back();
		p.specA = a; p.specB = b; p.out = o;
		p.label = std::filesystem::u8path(o).stem().u8string();
		const size_t vs = p.label.find("__vs__");
		if(vs != string::npos) p.label.replace(vs, 6, " 対 ");
	};
	const bool multi = (string(argv[1]) == "--pair");
	string out;
	long long threads = 1, level = 8, limit = 0, open_moves = 4, solve_turn = g_solve_turn, prog_base = 0, prog_total = 0;
	for(int i = multi ? 1 : 3; i < argc; i++)
	{
		const string a = argv[i];
		const auto need = [&]() -> const char* { if(i + 1 >= argc) { cerr << a << " の値がありません\n" << usage; exit(2); } return argv[++i]; };
		if(multi && a == "--pair") { const string x = need(), y = need(), o = need(); add_pair(x, y, o); }
		else if(!multi && a == "--out") out = need();
		else if(a == "--threads") threads = parse_positive(need());
		else if(a == "--level") level = parse_positive(need());
		else if(a == "--solve-turn") solve_turn = parse_positive(need());
		else if(a == "--open-moves") open_moves = parse_positive(need());
		else if(a == "--limit") limit = parse_positive(need());
		else if(a == "--verify") g_verify = true;
		else if(a == "--solver")
		{
			if(string(need()) != "v3") { cerr << "--solver は v3 だけ\n"; return 2; }
			if(!USE_SOLVER) { cerr << "--solver は、AVX2 を使えるビルド(-march=native)でだけ使えます\n"; return 2; }
			g_solve_by_solver = true;
		}
		else if(a == "--progress-base") { const char* v = need(); prog_base = (string(v) == "0") ? 0 : parse_positive(v); }
		else if(a == "--progress-total") prog_total = parse_positive(need());
		else { cerr << "不明な引数: " << a << "\n" << usage; return 2; }
	}
	if(!multi)
	{
		if(out.empty()) { cerr << "--out が必要です\n" << usage; return 2; }
		add_pair(argv[1], argv[2], out);
	}
	for(size_t i = 0; i < pairs.size(); i++)
		for(size_t j = 0; j < i; j++)
			if(pairs[i]->out == pairs[j]->out) { cerr << "同じ出力先が 2 回指定されています: " << pairs[i]->out << endl; return 2; }
	if(threads < 0 || level < 0 || limit < 0 || open_moves < 0 || prog_base < 0 || prog_total < 0) { cerr << "--threads / --level / --limit / --open-moves は正の整数\n"; return 2; }
	if(level < 2 || level > SOLVE_DEPTH) { cerr << "--level は 2〜" << SOLVE_DEPTH << endl; return 2; }
	if(solve_turn < SOLVE_TURN_MIN || solve_turn > SOLVE_TURN_MAX) { cerr << "--solve-turn は " << SOLVE_TURN_MIN << "〜" << SOLVE_TURN_MAX << endl; return 2; }
	if(open_moves < 1 || open_moves > 6) { cerr << "--open-moves は 1〜6" << endl; return 2; }
	g_solve_turn = (int)solve_turn;

	init_lines();
	init_sq_lines();
	init_eval_tbl2();
	string tables_dir;
	{
		// 判定表(全スレッドで共有。読むだけ)。定跡と同じく、リポジトリの直下か 1〜2 階層下で起動してよい
		string err, used;
		bool ok = false;
		for(const char* pre : {"", "../", "../../"})
		{
			used = string(pre) + ENDGAME_TABLES;
			if(!std::filesystem::exists(used)) continue;
			ok = g_endgame_table.load(used, &err);
			tables_dir = used;
			break;
		}
		if(!ok) { cerr << "判定表が読めません(" << used << "): " << (err.empty() ? "フォルダがありません" : err) << endl; return 1; }
	}

	for(auto& p : pairs) { prepare(p->specA, p->A); prepare(p->specB, p->B); }
	string solve_note = SOLVE_ENDGAME;   // 記録のヘッダに書く、全読みの方法
#if USE_SOLVER
	{
		bool need = g_solve_by_solver;
		for(auto& p : pairs) need |= p->A.fast.solver.from || p->B.fast.solver.from;
		string err;
		if(need && !solver::init(tables_dir, &err)) { cerr << err << endl; return 1; }
		if(need) printf("solver: %s\n", solver::describe().c_str());
		if(g_solve_by_solver) solve_note = "solve_endgame=solver[" + solver::describe() + "]";   // 上限を超えた局は、いままでの全読みで決める
	}
#endif

	const string open_path = openings_path((int)open_moves);
	vector<vector<pair<int, int> > > openings = load_openings(open_path);
	if(openings.empty()) { cerr << "定跡が読めません: " << open_path << endl; return 1; }
	for(const auto& op : openings)
		if((long long)op.size() != open_moves) { cerr << "定跡の手数が " << open_moves << " ではありません: " << open_path << endl; return 1; }
	const int n_all = (int)openings.size();
	const int n_use = (limit > 0 && limit < n_all) ? (int)limit : n_all;
	vector<int> use(n_use);   // 使う初期局面の番号(--limit は先頭から)
	for(int i = 0; i < n_use; i++) use[i] = i;

	// 組ごとに条件のヘッダを照合し、残りの局を全組まとめて 1 つの列に並べる(組は指定された順)。
	// ヘッダは再開時に照合する。スレッド数と組の順番は結果に影響しないので含めない
	struct Task { Pair* p; int g, side; };
	vector<Task> tasks;
	const long long total = 2LL * n_use;
	vector<vector<string> > headers;
	char buf[512];
	for(auto& p : pairs)
	{
		vector<string> header;
		header.push_back("# rating_match v1");
		header.push_back("# A=" + p->A.spec + " name=" + p->A.name() + " eval=" + p->A.kind());
		header.push_back("# B=" + p->B.spec + " name=" + p->B.name() + " eval=" + p->B.kind());
		snprintf(buf, sizeof(buf), "# level=%lld solve_turn=%d solve_depth=%d openings=%s n_openings=%d/%d verify=%d USE_ENDGAME_R2=%d USE_ENDGAME_CUT=%d seed=%u",
		         level, g_solve_turn, SOLVE_DEPTH, open_path.c_str(), n_use, n_all, (int)g_verify, USE_ENDGAME_R2, USE_ENDGAME_CUT, SEED_BASE);
		vector<string> legacy = header;
		header.push_back(string(buf) + " " + solve_note);
		legacy.push_back(g_solve_by_solver ? header.back() : buf);   // 読み切りの探索器で決めた記録は、ほかの記録と混ぜない

		set<pair<int, int> > done;
		string err;
		if(!load_existing(p->out, header, legacy, done, err)) { cerr << "エラー: " << p->out << ": " << err << endl; return 1; }
		for(const int g : use)
			for(int side = 0; side < 2; side++)
				if(!done.count({g, side})) { tasks.push_back({p.get(), g, side}); p->remaining++; }
		p->already = p->finished = (long long)done.size();
		headers.push_back(move(header));

		printf("%s\n  A = %s (%s) eval: %s\n  B = %s (%s) eval: %s\n  games=%lld 記録済み=%lld 残り=%zu\n", p->label.c_str(),
		       p->A.name().c_str(), p->A.spec.c_str(), p->A.kind().c_str(), p->B.name().c_str(), p->B.spec.c_str(), p->B.kind().c_str(),
		       total, p->already, p->remaining);
	}
	printf("config: level=%lld solve_turn=%d openings=%d/%d threads=%lld verify=%d\n", level, g_solve_turn, n_use, n_all, threads, (int)g_verify);
	fflush(stdout);
	if(tasks.empty()) { printf("すべて記録済みです\n"); return 0; }

	if(threads > (long long)tasks.size()) threads = (long long)tasks.size();

	// 打つ局が残っている組の CSV を追記モードで開く(新規ならヘッダを書く)
	for(size_t i = 0; i < pairs.size(); i++)
	{
		Pair& p = *pairs[i];
		if(p.remaining == 0) continue;
		const bool fresh = !std::filesystem::exists(p.out) || std::filesystem::file_size(p.out) == 0;
		p.fp = fopen(p.out.c_str(), "ab");
		if(!p.fp) { cerr << "書き込めません: " << p.out << endl; return 1; }
		if(fresh)
		{
			for(const string& h : headers[i]) fprintf(p.fp, "%s\n", h.c_str());
			fprintf(p.fp, "%s\n", CSV_COLUMNS);
			fflush(p.fp);
		}
	}

	long long all_done = prog_base;   // 全体の何局目か(渡されなかった記録済みの組も数える)
	for(auto& p : pairs) all_done += p->already;
	if(prog_total == 0) prog_total = prog_base + total * (long long)pairs.size();

	mutex mtx;   // 出力と、Pair・all_done・played の更新を守る
	atomic<size_t> next{0};
	long long played = 0;   // 今回の実行で打ち終えた局数
	const auto wall_st = chrono::steady_clock::now();
	{
		vector<thread> pool;
		for(int tid = 0; tid < (int)threads; tid++)
		{
			pool.emplace_back([&]()
			{
				while(true)
				{
					const size_t k = next++;
					if(k >= tasks.size()) break;
					Pair& p = *tasks[k].p;
					const int g = tasks[k].g, side = tasks[k].side;
					const GameResult r = play_one(p.A, p.B, (int)level, g, openings[g], side);

					char line[256];
					char val[32] = "";
					if(r.has_value) snprintf(val, sizeof(val), "%d", r.solve_value);
					char act[2] = {r.actual, 0};
					snprintf(line, sizeof(line), "%d,%d,%c,%s,%d,%s,%s,%.3f,%lld\n",
					         g, side, r.result, r.how, r.end_turn, val, act, r.sec, r.nodes);
					lock_guard<mutex> lk(mtx);
					fputs(line, p.fp);
					fflush(p.fp);   // 1 局ごとに書き出す(落ちても記録済みの局は残る)
					if(r.result == 'A') p.cnt[0]++;
					else if(r.result == 'B') p.cnt[1]++;
					else if(r.result == 'D') p.cnt[2]++;
					else p.errors++;
					p.finished++; p.remaining--; all_done++; played++;
					// 途中経過: 全体とこの組の何局目か。経過時間と、全体の残り時間の目安(今回の平均ペースから)
					const double el = chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - wall_st).count() / 1e3;
					const double eta = el / played * (double)((long long)tasks.size() - played);
					const auto hms = [](double t, char* o, size_t n) { long long x = (long long)t; snprintf(o, n, "%lld:%02lld:%02lld", x / 3600, x / 60 % 60, x % 60); };
					char s_el[32], s_eta[32];
					hms(el, s_el, sizeof(s_el));
					hms(eta, s_eta, sizeof(s_eta));
					printf("[全体 %lld/%lld (%.1f%%) | %s %lld/%lld] opening %4d %s: %c (%s, %d手) %7.3f sec | 経過 %s 残り目安(全体) %s\n",
					       all_done, prog_total, 100.0 * all_done / prog_total, p.label.c_str(), p.finished, total,
					       g, side == 0 ? "A先手" : "B先手", r.result, r.how, r.end_turn, r.sec, s_el, s_eta);
					if(r.actual && r.actual != r.result)
						printf("  !! 検証不一致: 全読み判定 %c / 実際 %c\n", r.result, r.actual);
					if(p.remaining == 0)
						printf("-- %s の全 %lld 局が終わりました(今回: A勝 %lld / B勝 %lld / 分 %lld / 判定不能 %lld)\n",
						       p.label.c_str(), total, p.cnt[0], p.cnt[1], p.cnt[2], p.errors);
					fflush(stdout);
				}
			});
		}
		for(thread& th : pool) th.join();
	}
	long long errors = 0;
	for(auto& p : pairs) { if(p->fp) fclose(p->fp); errors += p->errors; }
	const double wall = chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - wall_st).count() / 1e3;
	printf("--------\n今回: %lld 局  wall %.1f sec\n", played, wall);
	return errors ? 3 : 0;
}

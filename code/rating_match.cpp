// =============================================================================
//  rating_match.cpp
//
//  レーティング計測用の対局プログラム。2 つのモデル A / B を、unique_opening の全初期局面
//  (4 手目まで・重複なし)から先後 1 局ずつ打たせ、1 局ごとの結果を CSV に追記する。
//  複数の組を 1 回の実行でまとめて打てる(--pair)。
//  通常は Rating/rate.py から呼ばれる。使い方・記録形式は Rating/README.md。
//
//  ■ match_weights.cpp との違い(探索部・評価関数・盤面は match_weights の plane 対戦と同じヘッダ)
//    - 読み深さ: SOLVE_TURN(既定 35)手目より前は level(既定 8)手読み、SOLVE_TURN 手目は全読み(深さ 33)。
//    - 打ち切り: SOLVE_TURN 手目を打った側の全読みの最善値で勝敗を確定し、それ以降は打たない。
//      34 手打った時点で空きは 30 マス。深さ 33 なら探索の末端はすべて決着局面になり、評価関数は呼ばれない
//      (勝ち = INF - turn / ±EG_WIN、満局 = 0)。したがって判定は両モデルの評価関数に依存しない。
//    - 評価関数: 常に plane 対戦用の探索部(ai_player_pvs_inc_id2.hpp)を使う。
//      plane の重み(*.bin)は EvalFnPlane、plane_US_stick の重み(*.stick)は EvalFnStick、それ以外(weights/alpha, weights/core)は EvalFnCore3(main_core3 と同じ)。
//      ランダム打ち(random8)は rate.py が weights/plane/ver0_0_zero.bin(重みが全部 0)を渡す。
//    - 乱数: 1 局ごとに (定跡番号, 先後) からシードを決める。AI も 1 局ごとに作り直す(置換表も新規)。
//      このため各局の結果はスレッド数や再開の有無に依存しない。
//    - 再開: --out の CSV に結果が 1 局ずつ追記される。同じ引数で再実行すると、記録済みの局を飛ばして続きから打つ。
//      ヘッダ(# で始まる行)の条件が今回の引数と違う場合は混ぜずにエラー終了する。
//
//  ■ 使い方
//    rating_match <A> <B> --out <結果.csv> [--threads N] [--level 8] [--limit K] [--verify]
//    rating_match --pair <A> <B> <結果.csv> [--pair ...] [--threads N] ...
//      --pair     : 1 組分の指定。複数書くと、書いた順に全組の局を 1 つの列に並べ、空いたスレッドが先頭から打つ。
//                   前の組の長い局が残っていても、ほかのスレッドは次の組へ進む(組の終わりを待たない)
//      <A> <B>    : 重みファイル(weights/plane/*.bin, weights/release/plane_US_stick/*.stick, weights/core/*.txt, weights/alpha/*.txt)
//      --threads  : 並列数(省略時 1)
//      --level    : SOLVE_TURN 手目より前の読み手数(省略時 8)
//      --limit    : 先頭 K 個の初期局面だけ使う(試運転用。条件に含まれるので本番の CSV とは混ざらない)
//      --verify   : 検証用。SOLVE_TURN 手目で止めずに最後まで全読みで打ち、実際の勝敗も記録する
//      --progress-base N --progress-total M : 途中経過の表示用(rate.py が渡す)。ここに渡さなかった記録済みの組の
//                   局数 N と、それも含めた全体の局数 M。省略時は渡した組だけで数える。結果には影響しない
//
//  ■ CSV の列(# 行の後の 1 行目が列名)
//    opening,side,result,how,end_turn,solve_value,actual,sec,nodes
//      opening     : 初期局面の番号(unique_openings_4.txt の並び、0 始まり)
//      side        : 0 = A が先手 / 1 = B が先手
//      result      : A から見た結果。A = A 勝ち / B = B 勝ち / D = 引き分け / E = 判定不能(全読みにならなかった)
//      how         : end = 盤上で決着 / solve = SOLVE_TURN 手目の全読みで判定
//      end_turn    : 決着した手数(end のとき)、または全読みした手数(solve のとき)
//      solve_value : 全読みの最善値(SOLVE_TURN 手目を打った側から見た値)。end のときは空
//      actual      : --verify のときの実際の結果(A/B/D)。それ以外は空
//      sec / nodes : その局にかかった時間 / 探索ノード数(-DBENCH のときだけ数える)
//
//  ビルド(rate.py が自動で行う):
//    g++ -std=c++17 -O2 -march=native -DBENCH -static code/rating_match.cpp -o Rating/bin/rating_match.exe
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
#ifndef SOLVE_TURN
#define SOLVE_TURN 35      // この手数(1 始まり)で全読みして勝敗を確定する
#endif
#ifndef SOLVE_DEPTH
#define SOLVE_DEPTH 33     // 全読みの深さ(ルートの 1 手 + 33)。残り 30 手を十分に覆う
#endif

// 探索内の乱数をスレッドローカルな生成器へ差し替える(match_weights.cpp と同じ仕組み)
#define AI_RNG g_match_rng

#include "common.hpp"
inline thread_local mt19937 g_match_rng;

// --verify のとき SOLVE_TURN 手目で止めずに最後まで打つ(SOLVE_TURN 手目以降の読み深さは常に全読み)
static bool g_verify = false;

#include "board.hpp"
#include "player.hpp"
#include "game.hpp"
#include "tt.hpp"
#include "board_inc.hpp"
#include "ai_player_pvs_inc_id.hpp"
#include "evaluate_core.hpp"

// 読み深さ: SOLVE_TURN 手目以降は全読み、それより前は level 手読み(ルートの 1 手 + level - 1)
#undef YON_DEPTH_TARGET
#define YON_DEPTH_TARGET(turn, level) ((turn) >= SOLVE_TURN ? SOLVE_DEPTH : (level) - 1)
#include "tt2.hpp"
#include "board_inc2.hpp"
#include "ai_player_pvs_inc_id2.hpp"
#include "evaluate_stick.hpp"
#include <cerrno>
#include <thread>
#include <mutex>
#include <atomic>
#include <set>
#include <filesystem>
#include <memory>

static_assert(SOLVE_TURN >= 6 && SOLVE_TURN <= BOARD_SIZE, "SOLVE_TURN out of range");
static_assert(SOLVE_DEPTH >= BOARD_SIZE - SOLVE_TURN, "SOLVE_DEPTH must cover all remaining moves");

// 評価関数(match_weights.cpp の EvalFnMatch2 と同じ)
struct EvalFnRating
{
	const PlaneWeights* pw;      // plane のモデルなら非 nullptr
	const StickWeights* sw;      // plane_US_stick のモデルなら非 nullptr
	const EvalWeightsCore2* w;   // どちらでもないモデルの重み
	bool sec;                    // この AI が後手か

	int operator()(const BoardInc2 &board, unsigned long long rMe, unsigned long long rYou, unsigned long long hand) const
	{
		if (pw) return EvalFnPlane{pw}(board, rMe, rYou, hand);
		if (sw) return EvalFnStick{sw}(board, rMe, rYou, hand);
		return EvalFnCore3{w, sec}(board, rMe, rYou, hand);
	}
};
using AI2 = AIPlayerPVSIncID2<EvalFnRating>;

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

static const char* const OPENINGS_PATH = "unique_opening/unique_openings_4.txt";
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
	const EvalWeightsCore2* w2 = nullptr; // plane でも plane_US_stick でもないモデルの重み
	const PlaneWeights* pw = nullptr;     // plane のモデルなら非 nullptr
	const StickWeights* sw = nullptr;     // plane_US_stick のモデルなら非 nullptr
	EvalWeightsCore2 slot2;
	PlaneWeights plane;
	StickWeights stick;

	const string& name() const { return pw ? pw->name : sw ? sw->name : w2->base.name; }
	const char* kind() const { return pw ? "plane" : sw ? "stick" : "core3"; }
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
	if(is_plane_file(spec))              { ok = m.plane.load(spec, &err); m.pw = &m.plane; }
	else if(StickWeights::is_file(spec)) { ok = m.stick.load(spec, &err); m.sw = &m.stick; }
	else                                 { ok = m.slot2.load(spec, &err); m.w2 = &m.slot2; }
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

	AI2 p1(level, EvalFnRating{white.pw, white.sw, white.w2, false});
	AI2 p2(level, EvalFnRating{black.pw, black.sw, black.w2, true });
	p1.set_random(0);
	p2.set_random(0);
	Game game(&p1, &p2, false, book);
	p1.set_game(&game);
	p2.set_game(&game);

	GameResult g{};
	g.actual = 0;
	enum Color solved_winner = Color::Draw;
	bool solved = false;

	enum State ret = State::Continue;
	int turn = 0;   // 0 始まり。turn 手目を打つと turn + 1 手打ったことになる
	while(turn < BOARD_SIZE)
	{
		ret = game.move(turn);
		if(ret == State::End) break;
		turn++;
		if(turn == SOLVE_TURN && !solved)
		{
			// SOLVE_TURN 手目(1 始まり)を打った側の全読みの最善値を読む。
			// ai_player_pvs_inc_id2.hpp は最善値を、turn(1 始まり)が奇数なら evaluatesfir_tmp[(turn+1)/2]、
			// 偶数なら evaluatessec_tmp[turn/2] に記録する。
			const int t1 = SOLVE_TURN;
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
static bool load_existing(const string& path, const vector<string>& header, set<pair<int, int> >& done, string& err)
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
		if(lines[i] != header[i])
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
	const char* usage = "usage: rating_match <A> <B> --out <結果.csv> [--threads N] [--level 8] [--limit K] [--verify]\n"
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
	long long threads = 1, level = 8, limit = 0, prog_base = 0, prog_total = 0;
	for(int i = multi ? 1 : 3; i < argc; i++)
	{
		const string a = argv[i];
		const auto need = [&]() -> const char* { if(i + 1 >= argc) { cerr << a << " の値がありません\n" << usage; exit(2); } return argv[++i]; };
		if(multi && a == "--pair") { const string x = need(), y = need(), o = need(); add_pair(x, y, o); }
		else if(!multi && a == "--out") out = need();
		else if(a == "--threads") threads = parse_positive(need());
		else if(a == "--level") level = parse_positive(need());
		else if(a == "--limit") limit = parse_positive(need());
		else if(a == "--verify") g_verify = true;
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
	if(threads < 0 || level < 0 || limit < 0 || prog_base < 0 || prog_total < 0) { cerr << "--threads / --level / --limit は正の整数\n"; return 2; }
	if(level < 2 || level > SOLVE_DEPTH) { cerr << "--level は 2〜" << SOLVE_DEPTH << endl; return 2; }

	init_lines();
	init_sq_lines();
	init_eval_tbl2();

	for(auto& p : pairs) { prepare(p->specA, p->A); prepare(p->specB, p->B); }

	vector<vector<pair<int, int> > > openings = load_openings(OPENINGS_PATH);
	if(openings.empty()) { cerr << "定跡が読めません" << endl; return 1; }
	const int n_all = (int)openings.size();
	const int n_use = (limit > 0 && limit < n_all) ? (int)limit : n_all;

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
		         level, SOLVE_TURN, SOLVE_DEPTH, OPENINGS_PATH, n_use, n_all, (int)g_verify, USE_ENDGAME_R2, USE_ENDGAME_CUT, SEED_BASE);
		header.push_back(buf);

		set<pair<int, int> > done;
		string err;
		if(!load_existing(p->out, header, done, err)) { cerr << "エラー: " << p->out << ": " << err << endl; return 1; }
		for(int g = 0; g < n_use; g++)
			for(int side = 0; side < 2; side++)
				if(!done.count({g, side})) { tasks.push_back({p.get(), g, side}); p->remaining++; }
		p->already = p->finished = (long long)done.size();
		headers.push_back(move(header));

		printf("%s\n  A = %s (%s) eval: %s\n  B = %s (%s) eval: %s\n  games=%lld 記録済み=%lld 残り=%zu\n", p->label.c_str(),
		       p->A.name().c_str(), p->A.spec.c_str(), p->A.kind(), p->B.name().c_str(), p->B.spec.c_str(), p->B.kind(),
		       total, p->already, p->remaining);
	}
	printf("config: level=%lld solve_turn=%d openings=%d/%d threads=%lld verify=%d\n", level, SOLVE_TURN, n_use, n_all, threads, (int)g_verify);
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

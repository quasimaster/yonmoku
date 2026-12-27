// =============================================================================
//  selfplay.cpp — 教師データ作成用の自己対戦(モデル開発 UI から使う)
//
//  code/main_plane.cpp と code/main_core3.cpp の main 後半にあった自己対戦部を移し、1 本で plane と core / alpha を扱う。
//  1 局の作り方(AI の作り方・set_random・定跡・Game・出力する値と書式)は移す前と同じ。探索・評価は同じヘッダをそのまま使う。
//    .bin(weights/plane/)         : EvalFnPlane  (main_plane と同じ)
//    .stick(weights/release/plane_US_stick/) : EvalFnStick(plane に、棒ごとの点数を足したもの)
//    .txt(weights/core, alpha)    : EvalFnCore3  (main_core3 と同じ。version 1 / 2 のどちらも読める)
//    .fast(weights/fast/)         : 高速版。元のモデル(plane / core / alpha)の重み + 見込みの薄い手を浅く読む枝刈り(code/fast_model.hpp、forward_prune.hpp)
//  評価関数の型ごとに対局の繰り返しをテンプレートで作り、起動時に選ぶ(評価のたびの分岐はない)。
//
//  移す前との違い(どれも 1 局の中身には関係しない):
//    - 試合数は「定跡数 × 巡回数(全スレッドの合計)」。試合 g(0 始まり)の定跡は openings[g % 定跡数]。
//      ワーカーは共有の添字から試合を 1 つずつ取る(スレッドごとの受け持ちはない)。各定跡はちょうど巡回数分打つ。
//    - 1 局ごとに試合番号付きで <run-dir>/games.csv に追記する。再開すると記録済みの試合を飛ばし、
//      打ちかけで終わった試合は最初から打ち直す。
//    - 全局が終わったら試合番号の順に 3 ファイルを書き出す(行 r = 定跡 r % 定跡数。移す前の結合結果と同じ並び)。
//    - スレッド数は <run-dir>/control.txt の時間帯表で途中から変わる(thread_gate.hpp)。
//    - 読み深さは --depth-stages の段階表(code/depth_stages.hpp)。
//  乱数は移す前と同じくグローバルの rng(common.hpp、種 5489)を全スレッドで共有する(AI_RNG を定義しない)。
//  したがって 1 スレッドなら移す前のプログラムを 1 スレッドで動かした結果とバイト単位で一致する。
//
//  使い方:
//    selfplay --model <weights/...bin|stick|txt|fast> --openings <unique_openings_N.txt> --passes <巡回数>
//             --depth-stages 1:7,27:15,29:33 --random <0〜100>
//             --run-dir <devui/runs/ID> --max-threads <1〜論理コア数>
//             --out-record <path> --out-first <path> --out-second <path>
//  標準出力(UI が読む。1 局ごと):
//    @@S total=.. done=..                     開始時
//    @@P done=.. total=.. white=.. black=.. draw=.. active=.. target=.. g=.. sec=..
//    @@T target=.. active=..                  目標スレッド数が変わったとき
//    @@END completed | @@END stopped          終了時(エラーは終了コード 1 / 2)
//
//  ビルド(devui/server.py が自動で行う):
//    g++ -std=c++17 -O3 -march=native -fopenmp -static devui/cpp/selfplay.cpp -o devui/bin/selfplay.exe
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
// turn>=45 で、最終盤の定理(code/endgame_rules.hpp。論理は Lean で証明済み)で確定した局面を打ち切る。-DUSE_ENDGAME_RULES=0 で従来と同じ。
#ifndef USE_ENDGAME_RULES
#define USE_ENDGAME_RULES 1
#endif
// turn>=57 の勝敗を判定表(code/endgame_table.hpp。表の値は Lean で検証済み)で確定し、それより深い読み直しを省く。59 手目以降の旧いゲート付き判定(USE_ENDGAME_CUT)は使われなくなる。
// 表は weights/endgame/ から読む(--endgame-tables で変更可)。読めないときは対局を始めずに終了する。-DUSE_ENDGAME_TABLE=0 で使わない。
#ifndef USE_ENDGAME_TABLE
#define USE_ENDGAME_TABLE 1
#endif
// 読み切りの探索器(code/solver/solver.hpp)。高速版の設定ファイルに solver の行があるモデルだけが使う。AVX2 が要る
#ifndef USE_SOLVER
#if defined(__AVX2__) && defined(__FMA__)
#define USE_SOLVER 1
#else
#define USE_SOLVER 0
#endif
#endif

#include <algorithm>
#include "../../code/common.hpp"
#include "../../code/board.hpp"
#include "../../code/player.hpp"
#include "../../code/game.hpp"

#include "../../code/depth_stages.hpp"           // 読み深さの段階表(main_plane / main_core3 と共通)
#include "../../code/tt2.hpp"
#include "../../code/board_inc2.hpp"
#include "../../code/ai_player_pvs_inc_id2.hpp"
#include "../../code/evaluate_stick.hpp"         // EvalFnStick(+ EvalFnPlane、EvalFnCore3)
#include "../../code/fast_model.hpp"             // 高速版モデル(.fast)

#include "thread_gate.hpp"

#include <atomic>
#include <cerrno>
#include <filesystem>
#include <mutex>
#include <thread>

namespace fs = std::filesystem;

// ===== 定跡(重複なし初手列)の読み込み(code/main_plane.cpp / main_core3.cpp から移した)=====
// unique_opening/gen_unique_openings.cpp が出力するテキストを実行時に読む。
//   形式: 1 行 1 手順で "    {{0,0}, {0,0}, {0,0}, {0,1}}," (手数は 4/5/6 手のいずれでも可)
// 実行ディレクトリが読めない場合に備えて候補パスを順に試す。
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
	if(!ifs)
	{
		cerr << "openings file not found: " << rel_path << endl;
		return {};
	}

	vector<vector<pair<int, int> > > openings;
	string line;
	while(getline(ifs, line))
	{
		size_t head = line.find_first_not_of(" \t");
		if(head == string::npos || line.compare(head, 2, "{{") != 0) continue;   // 宣言行 / "};" を読み飛ばす

		vector<int> nums;                                 // 行中の整数を全て拾う(= {x,y} の並び)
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
		if(nums.empty() || nums.size() % 2 != 0)
		{
			cerr << "skip malformed opening line: " << line << endl;
			continue;
		}

		vector<pair<int, int> > op;
		bool ok = true;
		for(size_t i = 0; i < nums.size(); i += 2)
		{
			if(nums[i] < 0 || nums[i] >= SIZE || nums[i + 1] < 0 || nums[i + 1] >= SIZE) { ok = false; break; }
			op.emplace_back(nums[i], nums[i + 1]);
		}
		if(!ok)
		{
			cerr << "skip out-of-range opening line: " << line << endl;
			continue;
		}
		openings.push_back(move(op));
	}
	cout << "openings loaded: " << openings.size() << " from " << used << endl;
	return openings;
}

// ===== 設定 =====
struct Config
{
	string model, openings, run_dir, out_record, out_first, out_second, depth_str;
	string endgame_tables = "weights/endgame";   // 判定表のフォルダ(UI はリポジトリの直下で起動する)
	string model_note;                           // games.csv のヘッダのモデルの行に足す文字(高速版の設定。ほかのモデルでは空)
	const ForwardPrune* prune = nullptr;         // 高速版の枝刈りの設定(ほかのモデルでは nullptr)
	const SolverSetting* solver = nullptr;       // 読み切りの探索器の設定(設定ファイルに solver の行が無ければ nullptr = 使わない)
	long long passes = 0;
	int random = -1;
	int max_threads = 0;
};

static const char* USAGE =
	"usage: selfplay --model <weights/...bin|stick|txt|fast> --openings <unique_openings_N.txt> --passes <n>\n"
	"                --depth-stages <1:7,27:15,29:33> --random <0-100> --run-dir <dir> --max-threads <n>\n"
	"                --out-record <path> --out-first <path> --out-second <path>\n"
	"                [--endgame-tables <dir>]   (省略時 weights/endgame)\n";

#if USE_SOLVER
// 全読みにする手番で、読み切りの探索器が読んでよい局面の数。既定の 1 億では足りない局面がごくまれにあり、足りないと 1 手に何時間もかかる読みに戻るので、大きくする。
// そのとき足りなかった 10 局は、どれも 5.3 億までで決まった
static const unsigned long long SELFPLAY_LIMIT_FULL = 2000000000ull;
#endif
static const string LIMIT_KEY = " limit_full=", LIMIT_MARK = "# limit_full=";
// 見出しの行から limit_full の値を抜き出し、行からは値を除く。無ければ空
static string take_limit(string& line)
{
	const size_t p = line.find(LIMIT_KEY);
	if(p == string::npos) return "";
	const size_t b = p + LIMIT_KEY.size();
	size_t e = b;
	while(e < line.size() && isdigit((unsigned char)line[e])) e++;
	const string v = line.substr(b, e - b);
	line.erase(b, e - b);
	return v;
}

// 1 局分の記録(games.csv の 1 行)
struct GameRow
{
	int result = -1;          // Color: 0 = Draw, 1 = White(先手), 2 = Black(後手)
	string first, second, record;
};

// 移す前の自己対戦部と同じ書式で 1 行を作る(値ごとにカンマ。末尾のカンマを含み、改行は含まない)
static string join_vals(const int* v, int from, int to)
{
	string s;
	s.reserve((to - from) * 6);
	for(int i = from; i < to; i++)
	{
		s += to_string(v[i]);
		s += ',';
	}
	return s;
}

static bool count_commas(const string& s, int n)
{
	int c = 0;
	for(char ch : s) if(ch == ',') c++;
	return c == n && !s.empty() && s.back() == ',';
}

// ===== 自己対戦の本体(評価関数の型ごとに作る)=====
template <class AIT, class MakeEval>
static int run(const Config& cfg, const vector<vector<pair<int, int> > >& openings, MakeEval make_eval)
{
	const long long nopen = (long long)openings.size();
	const long long total = nopen * cfg.passes;
	const string games_path = (fs::path(cfg.run_dir) / "games.csv").string();
	const string control_path = (fs::path(cfg.run_dir) / "control.txt").string();
	const string threads_log = (fs::path(cfg.run_dir) / "threads.log").string();
	const int level = g_depth_stages.depth[0] + 1;   // AI の level は読み深さの式にしか使われない(depth_stages.hpp で決まる)

	// ---- games.csv のヘッダ(再開時に照合する)----
	std::error_code ec;
	const long long model_size = (long long)fs::file_size(cfg.model, ec);
	vector<string> header = {
		"# selfplay v1",
		"# model=" + cfg.model + " size=" + to_string(model_size) + cfg.model_note,
		"# openings=" + cfg.openings + " count=" + to_string(nopen),
		"# passes=" + to_string(cfg.passes) + " total=" + to_string(total) + " depth_stages=" + depth_stages_str(g_depth_stages)
			+ " random=" + to_string(cfg.random),
		"g,result,sec|first_evaluate|second_evaluate|record",
	};

	// ---- 再開: 記録済みの試合を読む ----
	vector<GameRow> rows(total);
	vector<char> done(total, 0);
	long long ndone = 0, cnt[3] = {0, 0, 0};
	size_t hi = 0;   // 読めたヘッダの行数(0 ならヘッダを書く)
	string limit_now, limit_rec;   // 読み切りの探索器の上限(limit_full): 今回の値と、記録の最後の値
	{ string h = header[1]; limit_now = take_limit(h); }
	if(fs::exists(games_path))
	{
		std::ifstream ifs(games_path, std::ios::binary);
		string all((std::istreambuf_iterator<char>(ifs)), std::istreambuf_iterator<char>());
		ifs.close();
		size_t pos = 0, good_end = 0;
		while(pos < all.size())
		{
			const size_t nl = all.find('\n', pos);
			if(nl == string::npos) break;                       // 書きかけの行(改行なし)は切り捨てる
			string line = all.substr(pos, nl - pos);
			if(!line.empty() && line.back() == '\r') line.pop_back();
			if(hi < header.size())
			{
				// 上限(limit_full)だけの違いは、続きから打ってよい。どの値でも勝敗は厳密で、上限を超えた局が別の(遅い)全読みになるだけだから
				string a = line, b = header[hi];
				if(hi == 1) { limit_rec = take_limit(a); take_limit(b); }
				if(a != b)
				{
					cerr << "games.csv の条件が今回の設定と違います(混ぜずに止めます)\n  記録: " << line << "\n  今回: " << header[hi] << endl;
					return 2;
				}
				hi++;
			}
			else if(line.compare(0, LIMIT_MARK.size(), LIMIT_MARK) == 0) limit_rec = line.substr(LIMIT_MARK.size());   // ここから後ろの局の上限
			else if(std::find(header.begin(), header.end(), line) != header.end())
			{
				// 以前の版は再開のたびにヘッダを書き足していた(Windows では追記で開いた直後の ftell が 0 を返すため)。
				// 同じヘッダの行は読み飛ばす
			}
			else
			{
				// g,result,sec|first|second|record
				size_t b1 = line.find('|'), b2 = string::npos, b3 = string::npos;
				if(b1 != string::npos) b2 = line.find('|', b1 + 1);
				if(b2 != string::npos) b3 = line.find('|', b2 + 1);
				long long g = -1;
				int res = -1;
				double sec = 0;
				bool ok = b3 != string::npos && line.find('|', b3 + 1) == string::npos
					&& sscanf(line.substr(0, b1).c_str(), "%lld,%d,%lf", &g, &res, &sec) == 3
					&& g >= 0 && g < total && res >= 0 && res <= 2;
				string f, s, r;
				if(ok)
				{
					f = line.substr(b1 + 1, b2 - b1 - 1);
					s = line.substr(b2 + 1, b3 - b2 - 1);
					r = line.substr(b3 + 1);
					ok = count_commas(f, 32) && count_commas(s, 32) && count_commas(r, 64);
				}
				if(!ok)
				{
					if(all.find('\n', nl + 1) == string::npos && nl + 1 >= all.size()) break;   // 最後の行だけなら切り捨てる
					cerr << "games.csv が壊れています(途中の行の形式が違います): " << line.substr(0, 80) << endl;
					return 2;
				}
				if(done[g]) { cerr << "games.csv に同じ試合番号が 2 回あります: " << g << endl; return 2; }
				done[g] = 1;
				rows[g].result = res;
				rows[g].first = move(f);
				rows[g].second = move(s);
				rows[g].record = move(r);
				cnt[res]++;
				ndone++;
			}
			pos = nl + 1;
			good_end = pos;
		}
		if(hi > 0 && hi < header.size()) { cerr << "games.csv のヘッダが途中で切れています" << endl; return 2; }
		if(good_end < all.size())
		{
			fs::resize_file(games_path, good_end, ec);
			if(ec) { cerr << "games.csv の書きかけの行を切り捨てられません: " << ec.message() << endl; return 1; }
			cout << "games.csv の書きかけの行(" << (all.size() - good_end) << " バイト)を切り捨てました" << endl;
		}
		if(hi == 0) { /* 空のファイル。下でヘッダを書く */ }
	}
	FILE* fp = fopen(games_path.c_str(), "ab");
	if(!fp) { cerr << "games.csv に書き込めません: " << games_path << endl; return 1; }
	if(hi == 0)   // ftell は使わない(Windows では "ab" で開いた直後に 0 を返すことがある)
	{
		for(const string& h : header) fprintf(fp, "%s\n", h.c_str());
		fflush(fp);
	}
	else if(limit_rec != limit_now)   // 前と違う上限で再開した。どの局からかを残す
	{
		fprintf(fp, "%s%s\n", LIMIT_MARK.c_str(), limit_now.c_str());
		fflush(fp);
		cout << "読み切りの探索器の上限を変えて再開します: " << limit_rec << " -> " << limit_now << endl;
	}

	// 打つ試合(番号の小さい順)
	vector<long long> todo;
	todo.reserve(total - ndone);
	for(long long g = 0; g < total; g++) if(!done[g]) todo.push_back(g);
	cout << "@@S total=" << total << " done=" << ndone << " remaining=" << todo.size() << endl;
	cout << "model: " << cfg.model << " / depth stages: " << depth_stages_str(g_depth_stages) << " / random: " << cfg.random
	     << " / max threads: " << cfg.max_threads << endl << flush;

	// ---- 時間帯別スレッド数 ----
	ThreadGate gate;
	std::atomic<bool> fin{false};
	std::mutex out_mtx;
	ThreadSchedule sched;
	{
		string err;
		if(!ThreadSchedule::load(control_path, cfg.max_threads, sched, &err)) { cerr << "control.txt: " << err << endl; return 2; }
	}
	int last_target = -1;
	bool last_stop = false;
	auto apply_schedule = [&](bool first) {
		string err;
		ThreadSchedule s;
		if(ThreadSchedule::load(control_path, cfg.max_threads, s, &err)) sched = s;
		else if(!first) { lock_guard<mutex> lk(out_mtx); printf("control.txt を読めません(前の設定のまま): %s\n", err.c_str()); fflush(stdout); }
		const int t = sched.target_at(local_minute_of_day());
		if(t != last_target || sched.stop != last_stop)
		{
			gate.set(t, sched.stop);
			const int act = gate.get_active();
			{
				lock_guard<mutex> lk(out_mtx);
				printf("@@T target=%d active=%d%s\n", t, act, sched.stop ? " stop=1" : "");
				fflush(stdout);
			}
			const bool fresh = !fs::exists(threads_log);
			FILE* tl = fopen(threads_log.c_str(), "ab");
			if(tl)
			{
				if(fresh) fprintf(tl, "time,target,active,stop\n");
				fprintf(tl, "%s,%d,%d,%d\n", local_time_str().c_str(), t, act, sched.stop ? 1 : 0);
				fclose(tl);
			}
			last_target = t;
			last_stop = sched.stop;
		}
	};
	// Game は終局時に盤面と棋譜を cout へ表示する。複数スレッドの表示が進捗行と混ざらないよう、対局中は cout を捨てる
	// (教師データは games.csv に書くので失われない。エラーは cerr に出る)。
	struct NullBuf : std::streambuf { int overflow(int c) override { return c; } } nullbuf;
	std::streambuf* cout_orig = cout.rdbuf(&nullbuf);
	// ---- スレッドごとの様子(workers.txt。UI が、詰まっている対局を見つけるのに使う)----
	// 終わらない対局は標準出力に何も出ないので、打っている途中の対局の経過時間を 2 秒ごとに書く。対局の中身には関係しない
	struct WorkerView { long long g = -1, last_g = -1; double last_sec = 0; chrono::steady_clock::time_point start; };   // g = 打っている試合(-1 = 休み)
	vector<WorkerView> view(cfg.max_threads);
	std::mutex view_mtx;
	const string workers_path = (fs::path(cfg.run_dir) / "workers.txt").string();
	auto write_workers = [&] {
		string s = "time " + to_string((long long)std::time(nullptr)) + "\n";
		{
			lock_guard<mutex> lk(view_mtx);
			const auto now = chrono::steady_clock::now();
			for(size_t i = 0; i < view.size(); i++)
			{
				const WorkerView& v = view[i];
				char buf[160];
				snprintf(buf, sizeof buf, "w %d %lld %.1f %lld %.3f\n", (int)i + 1, v.g, v.g < 0 ? 0.0 : chrono::duration<double>(now - v.start).count(), v.last_g, v.last_sec);
				s += buf;
			}
		}
		FILE* f = fopen((workers_path + ".tmp").c_str(), "wb");
		if(!f) return;
		const bool ok = fwrite(s.data(), 1, s.size(), f) == s.size();
		std::error_code wec;                                             // 読まれている最中は置き換えられない。次の回に書ければよい
		if(fclose(f) == 0 && ok) fs::rename(workers_path + ".tmp", workers_path, wec);
	};
	apply_schedule(true);
	write_workers();
	std::thread monitor([&] {
		while(!fin.load())
		{
			for(int i = 0; i < 20 && !fin.load(); i++) std::this_thread::sleep_for(std::chrono::milliseconds(100));
			if(!fin.load()) { apply_schedule(false); write_workers(); }
		}
	});

	// ---- ワーカー ----
	std::atomic<size_t> next{0};
	vector<std::thread> pool;
	for(int w = 0; w < cfg.max_threads; w++)
	{
		pool.emplace_back([&, w] {
			while(gate.acquire())
			{
				const size_t k = next++;
				if(k >= todo.size()) { gate.exhaust(); gate.release(); break; }
				const long long g = todo[k];
				const auto st = chrono::steady_clock::now();
				{ lock_guard<mutex> lk(view_mtx); view[w].g = g; view[w].start = st; }

				// ↓ 移す前の自己対戦部と同じ 1 局
				AIT p1(level, make_eval(false));
				AIT p2(level, make_eval(true));
				p1.prune = p2.prune = cfg.prune;
#if USE_SOLVER
				p1.solver_setting = p2.solver_setting = cfg.solver;
				if(cfg.solver) solver::reset();   // 前の局の続きで読まない(結果が、局をどのスレッドがどの順で打つかに左右されないように)
#endif
				p1.set_random(cfg.random);
				p2.set_random(cfg.random);//一部ランダム
				Game game(&p1, &p2, false, openings[g % nopen]);   // ★定跡ファイルの手順を初手に使う
				p1.set_game(&game);
				p2.set_game(&game);
				enum Color r = game.game();
				// ↑ ここまで

				const double sec = chrono::duration<double>(chrono::steady_clock::now() - st).count();
				string f = join_vals(game.evaluatesfir_tmp, 1, 33);
				string s = join_vals(game.evaluatessec_tmp, 1, 33);
				string rc = join_vals(game.record_tmp, 0, 64);
				{
					lock_guard<mutex> lk(out_mtx);
					fprintf(fp, "%lld,%d,%.3f|%s|%s|%s\n", g, (int)r, sec, f.c_str(), s.c_str(), rc.c_str());
					fflush(fp);   // 1 局ごとに書き出す(落ちても記録済みの局は残る)
					rows[g].result = (int)r;
					rows[g].first = move(f);
					rows[g].second = move(s);
					rows[g].record = move(rc);
					done[g] = 1;
					cnt[(int)r]++;
					ndone++;
					printf("@@P done=%lld total=%lld white=%lld black=%lld draw=%lld active=%d target=%d g=%lld sec=%.3f\n",
					       ndone, total, cnt[Color::White], cnt[Color::Black], cnt[Color::Draw], gate.get_active(), last_target, g, sec);
					fflush(stdout);
				}
				{ lock_guard<mutex> lk(view_mtx); view[w].g = -1; view[w].last_g = g; view[w].last_sec = sec; }
				gate.release();
			}
		});
	}
	for(auto& th : pool) th.join();
	fin = true;
	monitor.join();
	fclose(fp);
	cout.rdbuf(cout_orig);

	if(ndone < total)
	{
		cout << "@@END stopped (" << ndone << "/" << total << ")" << endl;
		return 0;
	}

	// ---- 完了: 全試合が 1 回ずつそろっているかを検査してから、試合番号の順に書き出す ----
	for(long long g = 0; g < total; g++)
		if(!done[g] || rows[g].result < 0) { cerr << "試合 " << g << " の記録がありません" << endl; return 1; }
	const string outs[3] = {cfg.out_record, cfg.out_first, cfg.out_second};
	for(const string& o : outs)
		if(fs::exists(o)) { cerr << "出力先に同名のファイルがあります(上書きしません): " << o << endl; return 1; }
	vector<string> tmps;
	for(const string& o : outs) tmps.push_back(o + ".devui_tmp");
	{
		// 移す前と同じくテキストモードの ofstream で書く(Windows では改行が CRLF になる)
		std::ofstream orec(tmps[0]), ofir(tmps[1]), osec(tmps[2]);
		if(!orec || !ofir || !osec) { cerr << "出力先に書き込めません" << endl; return 1; }
		for(long long g = 0; g < total; g++)
		{
			ofir << rows[g].first << '\n';
			osec << rows[g].second << '\n';
			orec << rows[g].record << '\n';
		}
		orec.close(); ofir.close(); osec.close();
		if(!orec || !ofir || !osec) { cerr << "書き出しに失敗しました" << endl; for(auto& t : tmps) fs::remove(t, ec); return 1; }
	}
	for(int i = 0; i < 3; i++)
	{
		if(fs::exists(outs[i]) || std::rename(tmps[i].c_str(), outs[i].c_str()) != 0)
		{
			cerr << "名前を変えられません: " << outs[i] << endl;
			for(auto& t : tmps) fs::remove(t, ec);
			return 1;
		}
	}
	cout << "wrote " << cfg.out_record << " / " << cfg.out_first << " / " << cfg.out_second << " (" << total << " 試合)" << endl;
	cout << "@@END completed" << endl;
	return 0;
}

int main(int argc, char** argv)
{
	Config cfg;
	for(int i = 1; i < argc; i++)
	{
		const string a = argv[i];
		auto need = [&]() -> const char* {
			if(i + 1 >= argc) { cerr << a << " の値がありません\n" << USAGE; exit(2); }
			return argv[++i];
		};
		auto num = [&](const char* s, long long lo, long long hi) -> long long {
			char* e = nullptr;
			errno = 0;
			const long long v = strtoll(s, &e, 10);
			if(errno || *e || e == s || v < lo || v > hi) { cerr << a << " は " << lo << "〜" << hi << " の整数\n"; exit(2); }
			return v;
		};
		if(a == "--model") cfg.model = need();
		else if(a == "--openings") cfg.openings = need();
		else if(a == "--passes") cfg.passes = num(need(), 1, 1000000000LL);
		else if(a == "--depth-stages") cfg.depth_str = need();
		else if(a == "--random") cfg.random = (int)num(need(), 0, 100);
		else if(a == "--run-dir") cfg.run_dir = need();
		else if(a == "--max-threads") cfg.max_threads = (int)num(need(), 1, 4096);
		else if(a == "--out-record") cfg.out_record = need();
		else if(a == "--out-first") cfg.out_first = need();
		else if(a == "--out-second") cfg.out_second = need();
		else if(a == "--endgame-tables") cfg.endgame_tables = need();
		else { cerr << "知らない引数: " << a << "\n" << USAGE; return 2; }
	}
	if(cfg.model.empty() || cfg.openings.empty() || !cfg.passes || cfg.depth_str.empty() || cfg.random < 0 || cfg.run_dir.empty()
	   || !cfg.max_threads || cfg.out_record.empty() || cfg.out_first.empty() || cfg.out_second.empty())
	{
		cerr << "引数が足りません\n" << USAGE;
		return 2;
	}
	const int hw = (int)std::thread::hardware_concurrency();
	if(hw > 0 && cfg.max_threads > hw) { cerr << "--max-threads は 1〜" << hw << "(論理コア数)" << endl; return 2; }
	{
		string err;
		if(!parse_depth_stages(cfg.depth_str.c_str(), g_depth_stages, &err)) { cerr << "--depth-stages: " << err << endl; return 2; }
	}

	init_lines();
	init_sq_lines();      // BoardInc の増分維持に必要
	init_eval_tbl2();     // flag_tbl + flag_tbl_sw

	const vector<vector<pair<int, int> > > openings = load_openings(cfg.openings);
	if(openings.empty()) { cerr << "no openings; abort self-play" << endl; return 2; }
	if((long long)openings.size() * cfg.passes > 2000000000LL) { cerr << "総試合数が大きすぎます" << endl; return 2; }

#if USE_ENDGAME_TABLE
	{
		string err;
		if(!g_endgame_table.load(cfg.endgame_tables, &err)) { cerr << "endgame table error: " << err << endl; return 1; }
		cout << "endgame table: " << cfg.endgame_tables << " (sha256 OK)" << endl;
	}
#endif

	if(fs::path(cfg.model).extension() == ".fast")
	{
		static PlaneWeights pw;
		static EvalWeightsCore2 cw;
		static FastModel fm;
		string err;
		if(!fm.load(cfg.model, pw, cw, &err)) { cerr << "fast model error: " << err << endl; return 1; }
		cout << "fast model: " << fm.name << " (base " << fm.base << ", " << fm.settings_str() << ")" << endl;
		cfg.prune = &fm.prune;
		cfg.model_note = " fast[" + fm.settings_str() + " base_sha256=" + fm.base_sha256 + "]";
#if USE_SOLVER
		if(fm.solver.from)
		{
			if(!solver::init(cfg.endgame_tables, &err)) { cerr << err << endl; return 1; }
			cfg.solver = &fm.solver;
			solver::limit_full = SELFPLAY_LIMIT_FULL;   // describe() より前に決める(見出しに書くため)
			cfg.model_note += " solver[" + solver::describe() + "]";   // 始める手番と上限は settings_str() に入っている
			cout << "solver: from turn " << fm.solver.from << " limit " << fm.solver.limit << " (" << solver::describe() << ")" << endl;
		}
#endif
		if(!fm.prune.any())   // 枝刈りをしない設定(元の読み方に、読み切りの探索器だけを足したモデルなど)は、元のモデルと同じ探索をそのまま使う
		{
			if(fm.is_plane()) return run<AIPlayerPVSIncID2<EvalFnPlane> >(cfg, openings, [](bool) { return EvalFnPlane{&pw}; });
			return run<AIPlayerPVSIncID2<EvalFnCore3> >(cfg, openings, [](bool sec) { return EvalFnCore3{&cw, sec}; });
		}
		using AIF = AIPlayerPVSIncID2<EvalFnPlane, true>;
		using AIFC = AIPlayerPVSIncID2<EvalFnCore3, true>;
		if(fm.is_plane()) return run<AIF>(cfg, openings, [](bool) { return EvalFnPlane{&pw}; });
		return run<AIFC>(cfg, openings, [](bool sec) { return EvalFnCore3{&cw, sec}; });
	}
	const bool plane = fs::path(cfg.model).extension() == ".bin";
	if(plane)
	{
		static PlaneWeights pw;
		string err;
		if(!pw.load(cfg.model, &err)) { cerr << "plane weights error: " << err << endl; return 1; }
		cout << "plane weights: " << pw.name << (pw.all_zero() ? " (all 0)" : "") << endl;
		using AIP = AIPlayerPVSIncID2<EvalFnPlane>;
		return run<AIP>(cfg, openings, [](bool) { return EvalFnPlane{&pw}; });
	}
	if(fs::path(cfg.model).extension() == ".stick")
	{
		static StickWeights sw;
		string err;
		if(!sw.load(cfg.model, &err)) { cerr << "stick weights error: " << err << endl; return 1; }
		cout << "stick weights: " << sw.name << endl;
		return run<AIPlayerPVSIncID2<EvalFnStick> >(cfg, openings, [](bool) { return EvalFnStick{&sw}; });
	}
	static EvalWeightsCore2 w;
	string err;
	if(!w.load(cfg.model, &err)) { cerr << "weights error: " << err << endl; return 1; }
	cout << "weights: " << w.base.name << (w.has_core() ? " core: on" : " core: all 0") << endl;
	using AIC = AIPlayerPVSIncID2<EvalFnCore3>;
	// main_core3 と同じく、先手 = EvalFnCore3{w, false}、後手 = EvalFnCore3{w, true}
	return run<AIC>(cfg, openings, [](bool sec) { return EvalFnCore3{&w, sec}; });
}

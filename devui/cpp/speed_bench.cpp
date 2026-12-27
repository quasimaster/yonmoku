// =============================================================================
//  speed_bench.cpp — モデルの計算速度を比べる(モデル開発 UI の「速さを測る」から使う)
//
//  測るもの: 教師データ作成 1 局分の計算時間。記録済みの対局(devui/bench/speed_games.txt)の全手番を、各モデルに読み直させる。
//    - どのモデルにも同じ局面を読ませる(対局させて測ると、局ごとの長さの違いが大きすぎて比べられない)
//    - 盤面は記録どおりに進め、AI と置換表は 1 局ごとに作り直す(自己対戦と同じ)。ランダムな手は無しで、全手番を読む
//    - 同じスレッド(= 同じコア)で、同じ局を全モデルに続けて読ませる。順番は局と周ごとにずらす。
//      ほかの処理の影響がどのモデルにも同じようにかかるので、時間の比は CPU の混み具合に左右されにくい
//    - 時計の時間ではなく、スレッドが使った CPU 時間(cpu_clock.hpp)
//    - 読んだ局面の数は何度測っても同じになる(変わったら、測った条件が違う)
//
//  使い方:
//    speed_bench --games <speed_games.txt> --out <結果.csv> --threads N --reps R --model <id> <重みファイル> <段階表> [--model ...]
//  結果の CSV: model,game,rep,sec,open,mid,late,end,nodes
//    sec = 1 局の CPU 時間(秒。AI を作る時間を含む)/ open.. = 〜18 手目, 19〜26, 27〜34, 35〜 に使った時間 / nodes = 読んだ局面の数
//  標準出力(UI が読む): @@S total=.. / @@P done=.. total=.. / @@END completed
//
//  ビルド(devui/server.py が自動で行う): g++ -std=c++17 -O3 -march=native -fopenmp -static devui/cpp/speed_bench.cpp -o devui/bin/speed_bench.exe
// =============================================================================
#include "cpu_clock.hpp"
#ifndef USE_ASSERT
#define NDEBUG
#endif
#define BENCH   // 読んだ局面の数を数える
#define USE_ENDGAME_R2 1       // ここから 4 つは selfplay.cpp と同じ
#define USE_ENDGAME_CUT 1
#define USE_ENDGAME_RULES 1
#define USE_ENDGAME_TABLE 1
#ifndef USE_SOLVER
#if defined(__AVX2__) && defined(__FMA__)
#define USE_SOLVER 1
#else
#define USE_SOLVER 0
#endif
#endif
#include "../../code/common.hpp"
inline thread_local mt19937 g_bench_rng;
#define AI_RNG g_bench_rng
#include "../../code/board.hpp"
#include "../../code/player.hpp"
#include "../../code/game.hpp"
#include "../../code/depth_stages.hpp"
// モデルごとに段階表が違うので、スレッドごとに今のモデルの表を指す
static thread_local const DepthStages* t_stages = nullptr;
static int bench_depth(int turn)
{
	int d = t_stages->depth[0];
	for(int k = 1; k < t_stages->n; k++) if(turn >= t_stages->from[k]) d = t_stages->depth[k];
	return d;
}
#undef YON_DEPTH_TARGET
#define YON_DEPTH_TARGET(turn, level) bench_depth(turn)
#include "../../code/tt2.hpp"
#include "../../code/board_inc2.hpp"
#include "../../code/ai_player_pvs_inc_id2.hpp"
#include "../../code/evaluate_stick.hpp"
#include "../../code/fast_model.hpp"
#include <atomic>
#include <filesystem>
#include <memory>
#include <mutex>
#include <thread>

struct BenchModel
{
	string id, path, stages_str;
	DepthStages stages;
	enum Kind { PLANE, STICK, CORE } kind = PLANE;   // 評価関数の種類
	bool prune = false;                               // 枝刈りをするか(高速版)
	PlaneWeights pw;
	StickWeights sw;
	EvalWeightsCore2 w;
	FastModel fast;
};

static bool load_games(const string& path, vector<vector<int> >& out)
{
	ifstream ifs(path);
	string line;
	while(getline(ifs, line))
	{
		if(line.empty() || line[0] == '#' || line[0] == '\r') continue;
		stringstream ss(line);
		vector<int> g;
		int v;
		Board b;
		while(ss >> v)
		{
			if(v < 0 || v > 15 || b.place(v % 4, 3 - v / 4) == State::Invalid) { cerr << "棋譜が正しくありません: " << line << endl; return false; }
			g.push_back(v);
		}
		if(g.size() < 5) { cerr << "棋譜が短すぎます: " << line << endl; return false; }
		out.push_back(g);
	}
	return !out.empty();
}

struct Row { double cyc[4] = {}, total = 0; long long nodes = 0; };

template<class AIT, class EV>
static Row play(const vector<int>& g, const BenchModel& m, EV ev)
{
	Row r;
	t_stages = &m.stages;
	const long long n0 = g_node_count;
	const unsigned long long c0 = cpuclock::cycles();
	{
		AIT p1(8, ev(false)), p2(8, ev(true));
		if(m.prune) p1.prune = p2.prune = &m.fast.prune;
#if USE_SOLVER
		p1.solver_setting = p2.solver_setting = &m.fast.solver;   // 設定ファイルに solver の行が無ければ使わない
		if(m.fast.solver.from) solver::reset();                    // selfplay.cpp と同じく、1 局ごとに表を空にする
#endif
		Game game(&p1, &p2, false);
		p1.set_game(&game);
		p2.set_game(&game);
		Board b;
		for(size_t i = 0; i < g.size(); i++)
		{
			if(i >= 4)   // 定跡の 4 手は読まない
			{
				const unsigned long long a = cpuclock::cycles();
				(i % 2 == 0 ? p1 : p2).move(b);
				const int t = (int)i + 1;
				r.cyc[t < 19 ? 0 : t < 27 ? 1 : t < 35 ? 2 : 3] += (double)(cpuclock::cycles() - a);
			}
			b.place(g[i] % 4, 3 - g[i] / 4);
		}
	}
	r.total = (double)(cpuclock::cycles() - c0);
	r.nodes = g_node_count - n0;
	return r;
}

int main(int argc, char** argv)
{
	string games_path, out, tables = "weights/endgame";
	int threads = 1, reps = 1;
	vector<unique_ptr<BenchModel> > ms;
	const auto usage = [] { cerr << "usage: speed_bench --games <txt> --out <csv> --threads N --reps R --model <id> <path> <stages> [--model ...] [--endgame-tables <dir>]" << endl; return 2; };
	for(int i = 1; i < argc; i++)
	{
		const string a = argv[i];
		if(i + (a == "--model" ? 3 : 1) >= argc) return usage();
		if(a == "--games") games_path = argv[++i];
		else if(a == "--out") out = argv[++i];
		else if(a == "--endgame-tables") tables = argv[++i];
		else if(a == "--threads") threads = atoi(argv[++i]);
		else if(a == "--reps") reps = atoi(argv[++i]);
		else if(a == "--model")
		{
			ms.emplace_back(new BenchModel);
			BenchModel& m = *ms.back();
			m.id = argv[++i]; m.path = argv[++i]; m.stages_str = argv[++i];
		}
		else return usage();
	}
	if(games_path.empty() || out.empty() || ms.empty() || threads < 1 || reps < 1) return usage();
	init_lines();
	init_sq_lines();
	init_eval_tbl2();
	string err;
	if(!g_endgame_table.load(tables, &err)) { cerr << "endgame table error: " << err << endl; return 1; }
	vector<vector<int> > games;
	if(!load_games(games_path, games)) { cerr << "対局の記録を読めません: " << games_path << endl; return 1; }
	for(auto& p : ms)
	{
		BenchModel& m = *p;
		if(!parse_depth_stages(m.stages_str.c_str(), m.stages, &err)) { cerr << m.id << " の段階表: " << err << endl; return 2; }
		const string ext = std::filesystem::path(m.path).extension().string();
		bool ok;
		if(ext == ".fast")
		{
			ok = m.fast.load(m.path, m.pw, m.w, &err);
			m.kind = m.fast.is_plane() ? BenchModel::PLANE : BenchModel::CORE;
			m.prune = m.fast.prune.any();   // selfplay.cpp と同じく、枝刈りをしない設定は元のモデルと同じ探索を使う
		}
		else if(ext == ".bin") { m.kind = BenchModel::PLANE; ok = m.pw.load(m.path, &err); }
		else if(ext == ".stick") { m.kind = BenchModel::STICK; ok = m.sw.load(m.path, &err); }
		else { m.kind = BenchModel::CORE; ok = m.w.load(m.path, &err); }
		if(!ok) { cerr << m.id << ": " << err << endl; return 1; }
#if USE_SOLVER
		if(m.fast.solver.from)
		{
			if(!solver::init(tables, &err)) { cerr << err << endl; return 1; }
			cout << "solver: from turn " << m.fast.solver.from << " limit " << m.fast.solver.limit << " (" << solver::describe() << ")" << endl;   // 次の行のモデルが使う
		}
#endif
		cout << "model: " << m.id << " (" << m.path << ") depth stages: " << m.stages_str << endl;
	}
	const vector<int> cores = cpuclock::fast_cores();
	if(!cores.empty() && threads > (int)cores.size()) threads = (int)cores.size();
	const int G = (int)games.size(), M = (int)ms.size(), T = G * reps;
	if(threads > T) threads = T;
	cout << "games: " << G << " / reps: " << reps << " / threads: " << threads << (cores.empty() ? " (コアの固定なし)" : " (速いコアに固定)") << endl;
	cout << "@@S total=" << T * M << " done=0" << endl;

	vector<vector<Row> > rows(T, vector<Row>(M));   // 秒に直した値
	std::atomic<int> next{0}, done{0};
	std::mutex mtx;
	std::streambuf* const cout_orig = cout.rdbuf();
	vector<std::thread> pool;
	for(int w = 0; w < threads; w++) pool.emplace_back([&, w] {
		if(!cores.empty()) cpuclock::pin(cores[w % cores.size()]);
		const double s0 = cpuclock::thread_sec();
		const unsigned long long c0 = cpuclock::cycles();
		vector<int> mine;
		for(int k; (k = next++) < T; )
		{
			const int g = k % G, rep = k / G;
			mine.push_back(k);
			for(int j = 0; j < M; j++)
			{
				const int mi = (j + g + rep) % M;   // 順番を局と周ごとにずらす
				const BenchModel& m = *ms[mi];
				g_bench_rng.seed(5489u);
				const auto plane = [&](bool) { return EvalFnPlane{&m.pw}; };
				const auto stick = [&](bool) { return EvalFnStick{&m.sw}; };
				const auto core = [&](bool sec) { return EvalFnCore3{&m.w, sec}; };
				if(m.kind == BenchModel::PLANE) rows[k][mi] = m.prune ? play<AIPlayerPVSIncID2<EvalFnPlane, true> >(games[g], m, plane) : play<AIPlayerPVSIncID2<EvalFnPlane> >(games[g], m, plane);
				else if(m.kind == BenchModel::STICK) rows[k][mi] = play<AIPlayerPVSIncID2<EvalFnStick> >(games[g], m, stick);
				else rows[k][mi] = m.prune ? play<AIPlayerPVSIncID2<EvalFnCore3, true> >(games[g], m, core) : play<AIPlayerPVSIncID2<EvalFnCore3> >(games[g], m, core);
				const int d = ++done;
				std::lock_guard<std::mutex> lk(mtx);
				printf("@@P done=%d total=%d\n", d, T * M);
				fflush(stdout);
			}
		}
		// サイクル数 → 秒。換算の比は、このスレッドの全体の CPU 時間から求める
		const double per = (cpuclock::thread_sec() - s0) / max(1.0, (double)(cpuclock::cycles() - c0));
		for(int k : mine) for(Row& r : rows[k]) { r.total *= per; for(double& c : r.cyc) c *= per; }
	});
	for(auto& t : pool) t.join();
	cout.rdbuf(cout_orig);

	// 読んだ局面の数は、周が違っても同じはず
	for(int m = 0; m < M; m++) for(int g = 0; g < G; g++) for(int r = 1; r < reps; r++)
		if(rows[r * G + g][m].nodes != rows[g][m].nodes) { cerr << "読んだ局面の数が周によって違います: " << ms[m]->id << " 局 " << g << endl; return 1; }
	FILE* f = fopen(out.c_str(), "wb");
	if(!f) { cerr << "書き込めません: " << out << endl; return 1; }
	fprintf(f, "model,game,rep,sec,open,mid,late,end,nodes\n");
	for(int k = 0; k < T; k++) for(int m = 0; m < M; m++)
	{
		const Row& r = rows[k][m];
		fprintf(f, "%s,%d,%d,%.6f,%.6f,%.6f,%.6f,%.6f,%lld\n", ms[m]->id.c_str(), k % G, k / G, r.total, r.cyc[0], r.cyc[1], r.cyc[2], r.cyc[3], r.nodes);
	}
	if(fclose(f) != 0) { cerr << "書き込めません: " << out << endl; return 1; }
	cout << "@@END completed" << endl;
	return 0;
}

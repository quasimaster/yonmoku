// =============================================================================
//  make_fast.cpp — モデル(plane / core / alpha)から高速版モデル(weights/fast/*.fast)を作る(モデル開発 UI から使う)
//
//  高速版の枝刈りは「静的評価と、level 手読んだ値との差の散らばり」を使う。この大きさは重みによって違うので、
//  モデルごとに測って .fast ファイルに書く。手順:
//    1. 元のモデルどうしで、最初の 4 手はランダム、その後は 4 手読み(15 % はランダムな手)で 38 手目まで対局する(GAMES 局)
//    2. 1 局から 2 局面を選び、探索の途中の局面に近づけるため、それぞれランダムに 2 手進める
//    3. 勝ち負けが見えていない局面で、静的評価と、枝刈りなしで 1〜cut_level 手読んだ値との差を集める
//    4. 手数の区分 × level ごとに平均と標準偏差を求める(平均から 3σ より外の値は 3σ に丸めてから標準偏差を取り直す)
//  乱数は局ごとに種を決めるので、結果はスレッド数に依存しない。打ち切り(cut)を使わない設定なら、測らずに書くだけで終わる。
//
//  使い方: make_fast --base <weights/plane/x.bin> --base-rel plane/x.bin --name <名前> --out <weights/fast/x.fast> [--threads N] [--games N]
//    読み方の設定(省略時は推奨の設定。意味は code/forward_prune.hpp。使わないものは off):
//      --lmr 3,4,2    浅読み: 残り何手以上で, 先頭の何手より後を, 何手浅く
//      --top off      手の絞り込み: 残り何手以上で, 先頭の何手だけ読むか(例 3,6)
//      --cut 4,2.0    打ち切り: 残り何手以下で, 標準偏差の何倍
//      --order 3      並べ替え: 残り何手以上で
//      --solver off   勝ち・引き分け・負けを、読み切りの探索器(code/solver/)で決める: v3,使い始める手番(例 v3,27)
//      --depth-plus 2 強さの計測で何手深く読むか / --stages <段階表> 教師データ作成で勧める段階表
//  既にあるファイルには書かない(終了コード 1)。
//  ビルド(devui/server.py が自動で行う): g++ -std=c++17 -O3 -march=native -fopenmp -static devui/cpp/make_fast.cpp -o devui/bin/make_fast.exe
// =============================================================================
#ifndef USE_ASSERT
#define NDEBUG
#endif
#define USE_ENDGAME_R2 1
#define USE_ENDGAME_CUT 1
#define USE_ENDGAME_RULES 1
#define USE_ENDGAME_TABLE 1
#include "../../code/common.hpp"
inline thread_local mt19937 g_cal_rng;
#define AI_RNG g_cal_rng
#include "../../code/board.hpp"
#include "../../code/player.hpp"
#include "../../code/game.hpp"
#include "../../code/depth_stages.hpp"   // 段階表の書式の確認(parse_depth_stages)だけに使う
#undef YON_DEPTH_TARGET
#define YON_DEPTH_TARGET(turn, level) ((level) - 1)   // 手順 1 の対局は決められた手数だけ読む
#include "../../code/tt2.hpp"
#include "../../code/board_inc2.hpp"
#include "../../code/ai_player_pvs_inc_id2.hpp"
#include "../../code/evaluate_plane.hpp"
#include "../../code/fast_model.hpp"
#include <filesystem>
#include <omp.h>

// 推奨の設定。
static const char* const STAGES = "1:9,19:11,27:13,35:15,39:27";
static const int DEPTH_PLUS = 2;   // ほかは ForwardPrune の既定値
static const unsigned SEED = 20261220u;
static const int MIN_SAMPLES = 100;

struct Sample { int bucket; int v[ForwardPrune::MAX_CUT + 1]; };

// 手順の 1〜3。got[局] に、静的評価(v[0])と 1〜LM 手読んだ値を入れる
template<class EV>
static void collect(const EV& ev, int threads, int games, int LM, vector<vector<Sample> >& got)
{
	using AI = AIPlayerPVSIncID2<EV>;
	#pragma omp parallel num_threads(threads)
	{
		AI ai(4, ev, 18);
		Game game(&ai, &ai, false);
		ai.set_game(&game);
		#pragma omp for schedule(dynamic, 8)
		for(int g = 0; g < games; g++)
		{
			seed_seq ss{SEED, (unsigned)g};
			g_cal_rng.seed(ss);
			mt19937& q = g_cal_rng;
			// 結果がスレッドの受け持ちに依存しないように、局ごとに置換表を空にする
			const auto clear = [&] { for(unsigned long long i = 0; i <= ai.tt.mask; i++) ai.tt.table[i].bound = TT_EMPTY; };
			clear();
			// 打てる手からランダムに 1 つ(相手の決勝点があれば防ぐ手だけから)。Player::move_random_hand は全スレッド共通の乱数を使うので、ここでは使わない
			const auto random_move = [&](const Board& c) {
				unsigned long long h = c.valid_move();
				if(h & Board::reach(c.You)) h &= Board::reach(c.You);
				for(int x = q() % __builtin_popcountll(h); x > 0; x--) h &= h - 1;
				return h & -h;
			};
			vector<Board> pos;
			Board b;
			for(int t = 0; t <= 38; t++)
			{
				if(t >= 6) pos.push_back(b);
				pair<int, int> xy;
				if(t < 4 || (q() % 100 < 15 && !(b.valid_move() & Board::reach(b.Me))))
				{
					const int v = __builtin_ctzll(random_move(b));
					xy = {X(v), Y(v)};
				}
				else xy = ai.move(b);
				if(b.place(xy.first, xy.second) != State::Continue) break;
			}
			for(int k = 0; k < 2 && !pos.empty(); k++)
			{
				Board c = pos[q() % pos.size()];
				bool ok = true;
				for(int j = 0; j < 2 && ok; j++)
				{
					if(c.valid_move() & Board::reach(c.Me)) ok = false;
					else c = c.place_fast_clone(random_move(c));
				}
				if(!ok || (c.valid_move() & (Board::reach(c.Me) | Board::reach(c.You)))) continue;
				const BoardInc2 bi = BoardInc2::from(c);
				Sample s;
				s.bucket = ForwardPrune::bucket(c.turn());
				for(int L = 0; L <= LM; L++) { clear(); s.v[L] = ai.evaluate_board(bi, L, -INF, INF, 0); }
				got[g].push_back(s);
			}
		}
	}
}

int main(int argc, char** argv)
{
	string base, rel, name, out, tables = "weights/endgame";
	string lmr, top, cut, order, stages = STAGES, solver = "off";   // 空 = 推奨の設定
	int threads = 1, games = 4000, plus = DEPTH_PLUS, solver_from = 0;
	for(int i = 1; i + 1 < argc; i += 2)
	{
		const string a = argv[i], v = argv[i + 1];
		if(a == "--base") base = v;
		else if(a == "--base-rel") rel = v;
		else if(a == "--name") name = v;
		else if(a == "--out") out = v;
		else if(a == "--endgame-tables") tables = v;
		else if(a == "--threads") threads = atoi(v.c_str());
		else if(a == "--games") games = atoi(v.c_str());
		else if(a == "--lmr") lmr = v;
		else if(a == "--top") top = v;
		else if(a == "--cut") cut = v;
		else if(a == "--order") order = v;
		else if(a == "--solver") solver = v;
		else if(a == "--stages") stages = v;
		else if(a == "--depth-plus") plus = atoi(v.c_str());
		else { cerr << "知らない引数: " << a << endl; return 2; }
	}
	if(base.empty() || rel.empty() || name.empty() || out.empty() || threads < 1 || games < 1 || argc % 2 == 0)
	{
		cerr << "usage: make_fast --base <weights/plane/x.bin> --base-rel plane/x.bin --name <名前> --out <weights/fast/x.fast> [--threads N] [--games N] [--endgame-tables <dir>]"
		        " [--lmr L,N,R|off] [--top L,N|off] [--cut L,T|off] [--order L|off] [--solver v3,T|off] [--depth-plus P] [--stages <段階表>]" << endl;
		return 2;
	}
	ForwardPrune fp;   // 既定の設定
	{
		const int OFF = ForwardPrune::OFF;
		char x;
		bool ok = true;
		if(lmr == "off") fp.lmr_level = OFF; else if(!lmr.empty()) ok &= sscanf(lmr.c_str(), "%d,%d,%d%c", &fp.lmr_level, &fp.lmr_moves, &fp.lmr_reduce, &x) == 3;
		if(!top.empty() && top != "off") ok &= sscanf(top.c_str(), "%d,%d%c", &fp.top_level, &fp.top_moves, &x) == 2;
		if(cut == "off") fp.cut_level = 0; else if(!cut.empty()) ok &= sscanf(cut.c_str(), "%d,%lf%c", &fp.cut_level, &fp.cut_t, &x) == 2 && fp.cut_level >= 1 && fp.cut_level <= ForwardPrune::MAX_CUT;
		if(order == "off") fp.order_level = OFF; else if(!order.empty()) ok &= sscanf(order.c_str(), "%d%c", &fp.order_level, &x) == 1;
		if(solver != "off") ok &= sscanf(solver.c_str(), "v3,%d%c", &solver_from, &x) == 1 && solver_from >= 20 && solver_from <= 60;
		DepthStages ds;
		string e;
		if(!ok || !parse_depth_stages(stages.c_str(), ds, &e)) { cerr << "読み方の設定が正しくありません " << e << endl; return 2; }
	}
	if(std::filesystem::exists(out)) { cerr << "同じ名前のファイルがあります(上書きしません): " << out << endl; return 1; }
	init_lines();
	init_sq_lines();
	init_eval_tbl2();
	string err;
	if(!g_endgame_table.load(tables, &err)) { cerr << "endgame table error: " << err << endl; return 1; }
	static PlaneWeights pw;
	static EvalWeightsCore2 cw;
	const string ext = std::filesystem::path(base).extension().string();
	const bool plane = ext == ".bin";
	if(!(plane ? pw.load(base, &err) : cw.load(base, &err))) { cerr << "weights error: " << err << endl; return 1; }
	if(plane && pw.all_zero()) { cerr << "重みが全部 0 のモデルからは作れません" << endl; return 1; }
	vector<unsigned char> raw;
	if(!FastModel::read_file(base, raw)) { cerr << "重みファイルが開けません: " << base << endl; return 1; }

	const int LM = fp.cut_level, B = ForwardPrune::BUCKETS;
	vector<vector<Sample> > got(games);
	if(LM > 0)
	{
		if(plane) collect(EvalFnPlane{&pw}, threads, games, LM, got);
		else collect(EvalFnCore3{&cw, false}, threads, games, LM, got);   // 先手用と後手用の重みは局面の手番で選ばれる
	}

	string text = "yonmoku-fast 1\n"
		"# 高速版モデル: 元の重み(base)はそのまま使い、見込みの薄い手を浅く読む。形式は code/fast_model.hpp、設定の意味は code/forward_prune.hpp\n"
		"name " + name + "\nbase " + rel + "\nbase_sha256 " + egtable::sha256_hex(raw) + "\nstages " + stages + "\ndepth_plus " + to_string(plus) + "\n";
	char line[160];
	const auto add = [&](bool on, const char* key, auto... v) { if(on) snprintf(line, sizeof(line), key, v...); else snprintf(line, sizeof(line), "%.*s off\n", (int)strcspn(key, " "), key); text += line; };
	add(fp.lmr_level != ForwardPrune::OFF, "lmr %d %d %d\n", fp.lmr_level, fp.lmr_moves, fp.lmr_reduce);
	add(fp.order_level != ForwardPrune::OFF, "order %d\n", fp.order_level);
	if(fp.top_level != ForwardPrune::OFF) add(true, "top %d %d\n", fp.top_level, fp.top_moves);
	add(fp.cut_level > 0, fp.cut_t * 10 == floor(fp.cut_t * 10) ? "cut %d %.1f\n" : "cut %d %.2f\n", fp.cut_level, fp.cut_t);
	if(solver_from) add(true, "solver v3 %d\n", solver_from);
	if(LM > 0) text += "# level 手読んだ値 - 静的評価。手数の区分(〜14, 15〜20, 21〜26, 27〜32, 33〜)、level、平均、標準偏差\n";
	for(int b = 0; b < B; b++) for(int L = 1; L <= LM; L++)
	{
		vector<double> x;
		for(const auto& g : got) for(const Sample& s : g)
			if(s.bucket == b && abs(s.v[L]) < ForwardPrune::HEUR && abs(s.v[0]) < ForwardPrune::HEUR) x.push_back(s.v[L] - s.v[0]);
		if((int)x.size() < MIN_SAMPLES) { cerr << "局面が足りません(区分 " << b << "、level " << L << " は " << x.size() << " 局面)。--games を増やしてください" << endl; return 1; }
		double m = 0;
		for(double v : x) m += v;
		m /= x.size();
		const auto sd = [&] { double s = 0; for(double v : x) s += (v - m) * (v - m); return sqrt(s / x.size()); };
		const double s0 = sd();
		for(double& v : x) v = min(m + 3 * s0, max(m - 3 * s0, v));
		const double s1 = max(sd(), 1.0);
		snprintf(line, sizeof(line), "sigma %d %d %.1f %.1f\n", b, L, m, s1);
		text += line;
		printf("区分 %d level %d: 局面 %zu 平均 %.1f 標準偏差 %.1f\n", b, L, x.size(), m, s1);
	}
	// 一時ファイルに書き、読み直せることを確かめてから名前を変える
	const string tmp = out + ".tmp";
	FILE* f = fopen(tmp.c_str(), "wb");
	if(!f || fwrite(text.data(), 1, text.size(), f) != text.size() || fclose(f) != 0) { cerr << "書き込めません: " << tmp << endl; return 1; }
	FastModel chk;
	std::error_code ec;
	if(!chk.parse(tmp, &err)) { cerr << "作ったファイルを読み直せません: " << err << endl; std::filesystem::remove(tmp, ec); return 1; }
	if(std::filesystem::exists(out) || rename(tmp.c_str(), out.c_str()) != 0) { cerr << "名前を変えられません: " << out << endl; std::filesystem::remove(tmp, ec); return 1; }
	cout << "wrote " << out << endl;
	return 0;
}

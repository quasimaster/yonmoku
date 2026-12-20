#include <stdlib.h>
#include <omp.h>

#include "../code/common.hpp"
#include "../code/board.hpp"
#include "../code/eval_weights_plane.hpp"   // PlaneWeights / plane_feat(探索側と同じ定義を使う)
#include "console_utf8.hpp"

// 鉛直 10 面の面パターン表(code/main_plane.cpp の評価関数)の重みを学習する。
// 参考: MachineLearning/main_gd_both.cpp(教師データの読み方・教師値の向き・損失・出力先の確認は同じ)
//
//   g++ -std=c++17 -O2 -march=native -fopenmp -static MachineLearning/main_gd_plane.cpp -o main_gd_plane
//   ./main_gd_plane
//
// 1 回の実行で先手用(fir = 黒番の局面)と後手用(sec = 白番の局面)の両方を学習し、
// 1 つのバイナリ重みファイル(weights/plane/verX_Y.bin)に書き出す。
// 試合数は教師データの行数から求める(3 ファイルの行数が一致しなければエラー)。
//
// ■ モデル
//   評価値 = 10 面の重みの和(手番ごとに 137,507 個。手数による区分なし、面の種類の区別なし)。
//   特徴量(状態番号)は code/plane_feature.hpp の定義をそのまま使う。
//
// ■ 学習する局面
//   - turn 5~59(record 添字 i = 3..57。i に石を置いた直後の turn は i + 2)。
//     先手用は i が奇数(黒番の局面)、後手用は i が偶数(白番の局面)。turn 60 以降は最終盤専用の評価なので学習しない。
//   - 探索が葉評価を呼ぶ局面(置けるマスに双方の即勝ちが無い)だけ。状態番号はこの条件でしか定義されない。
//   - 教師値が有効(-INF < 値 < INF)な局面だけ。
//   教師値は main_gd_both.cpp と同じ: 先手用は evaluatessec[i / 2]、後手用は evaluatesfir[i / 2]
//   (直前に指した側の探索値。目標の勝率は p = 1 - 1 / (1 + exp(-教師値 / 400))、±1840 の外は 0.99 / 0.01)。
//
// ■ 学習の方法(main_gd_both.cpp から変えた点)
//   - 損失は同じ交差エントロピー。評価値が重みの和なので損失は下に凸で、極値は 1 つしかない。
//   - 勾配に比例して動かす方式(Adam、全局面を 1 回見るごとに 1 回更新)。実数で学習し、最後に整数へ丸める。
//   - 初期値は INIT_RANDOM_RANGE で切り替える。0 なら全部 0、正の値ならその範囲の乱数から始め、
//     学習の最後に「教師データに一度も出なかった配置」の重みを 0 に戻す。
//   - 過学習を防ぐため K 分割交差検証で反復回数を決める:
//       1. 試合を K 個の重ならない組に分ける。
//       2. 各組を確認用にして残りで学習し、確認用の損失が最小になった反復回数を記録する(K 回)。
//       3. その平均の反復回数だけ、全試合を使って学習し直す。これが出力する重みになる。
//     手番 2 × K 回の学習は互いに独立なので、THREAD_NUM 本のスレッドで同時に回す(1 回の学習は 1 スレッド)。

// ===== 設定 =====================================================
// ★下の値はコマンドライン引数で上書きできる(省略時はここに書いた値。モデル開発 UI から使う)。
//   引数の一覧は usage(--help)を参照。
// 教師データ(1 行 = 1 試合)
static const char *INPUT_FIRST_EVALUATE  = "../teacher/first_evaluate.csv";
static const char *INPUT_SECOND_EVALUATE = "../teacher/second_evaluate.csv";
static const char *INPUT_RECORD          = "../teacher/record.csv";

// 出力する重みファイルのモデル名(ASCII、31 文字まで)と出力先。
static const char *WEIGHTS_NAME        = "ver0.1";
static const char *OUTPUT_WEIGHTS_PATH = "weights/plane/ver0_1.bin";

// 使うスレッド数。1 ~ この PC の論理コア数(omp_get_num_procs())。範囲外ならエラーで終了する。
static int THREAD_NUM = 1;

// K 分割交差検証の分割数(2 以上)。試合の組分けは FOLD_SEED で決まる(同じ値なら毎回同じ組分け)。
static int      K_FOLD    = 10;
static unsigned FOLD_SEED = 12345;

// 重みの初期値。0 = 全部 0 から。正の値 r = [-r, r] の一様乱数から(最後に未出現の配置を 0 に戻す)。
static int      INIT_RANDOM_RANGE = 0;
static unsigned INIT_RANDOM_SEED  = 1;

// Adam の設定。LEARNING_RATE は 1 回の更新で重みが動く大きさの目安(評価値の単位)。
static double LEARNING_RATE = 2.0;
static double ADAM_BETA1    = 0.9;
static double ADAM_BETA2    = 0.999;
static double ADAM_EPS      = 1e-8;

// 交差検証の各回の打ち切り: 確認用の損失が PATIENCE 回続けて改善しなければ止める。MAX_ITER は上限。
static int MAX_ITER = 3000;
static int PATIENCE = 30;
// ================================================================

// --progress: UI 用の進捗行(@@P で始まる)を追加で出す。付けなければ出力は従来と同一。
static bool PROGRESS = false;
static const int PROGRESS_EVERY = 10;   // 交差検証の各回で何反復ごとに出すか

static const char *USAGE =
	"usage: main_gd_plane [--first <csv>] [--second <csv>] [--record <csv>] [--name <名前>] [--out <bin>]\n"
	"                     [--threads <n>] [--k-fold <n>] [--fold-seed <n>] [--init-range <n>] [--init-seed <n>]\n"
	"                     [--lr <x>] [--beta1 <x>] [--beta2 <x>] [--eps <x>] [--max-iter <n>] [--patience <n>] [--progress]\n"
	"  省略した値はソース先頭の設定部の値を使う。\n";

// 引数で設定値を上書きする。不正なら usage を出して false。
static bool parse_args(int argc, char **argv)
{
	for(int i = 1; i < argc; i++)
	{
		const string a = argv[i];
		if(a == "--progress") { PROGRESS = true; continue; }
		if(i + 1 >= argc) { cerr << a << " の値がありません(または知らない引数)\n" << USAGE; return false; }
		const char *v = argv[++i];
		char *e = nullptr;
		errno = 0;
		const long long iv = strtoll(v, &e, 10);
		const bool is_int = !errno && e != v && *e == 0;
		e = nullptr;
		errno = 0;
		const double dv = strtod(v, &e);
		const bool is_dbl = !errno && e != v && *e == 0;
		auto need_int = [&](long long lo, long long hi) {
			if(!is_int || iv < lo || iv > hi) { cerr << a << " は " << lo << "~" << hi << " の整数\n"; return false; }
			return true;
		};
		if(a == "--first") INPUT_FIRST_EVALUATE = v;
		else if(a == "--second") INPUT_SECOND_EVALUATE = v;
		else if(a == "--record") INPUT_RECORD = v;
		else if(a == "--name") WEIGHTS_NAME = v;
		else if(a == "--out") OUTPUT_WEIGHTS_PATH = v;
		else if(a == "--threads") { if(!need_int(1, 4096)) return false; THREAD_NUM = (int)iv; }   // 論理コア数の検査は main で行う
		else if(a == "--k-fold") { if(!need_int(2, 255)) return false; K_FOLD = (int)iv; }
		else if(a == "--fold-seed") { if(!need_int(0, 4294967295LL)) return false; FOLD_SEED = (unsigned)iv; }
		else if(a == "--init-range") { if(!need_int(0, 32767)) return false; INIT_RANDOM_RANGE = (int)iv; }
		else if(a == "--init-seed") { if(!need_int(0, 4294967295LL)) return false; INIT_RANDOM_SEED = (unsigned)iv; }
		else if(a == "--max-iter") { if(!need_int(1, 100000000)) return false; MAX_ITER = (int)iv; }
		else if(a == "--patience") { if(!need_int(1, 100000000)) return false; PATIENCE = (int)iv; }
		else if(a == "--lr" || a == "--beta1" || a == "--beta2" || a == "--eps")
		{
			if(!is_dbl || !(dv > 0) || ((a == "--beta1" || a == "--beta2") && !(dv < 1))) { cerr << a << " の値が不正です: " << v << "\n"; return false; }
			(a == "--lr" ? LEARNING_RATE : a == "--beta1" ? ADAM_BETA1 : a == "--beta2" ? ADAM_BETA2 : ADAM_EPS) = dv;
		}
		else { cerr << "知らない引数: " << a << "\n" << USAGE; return false; }
	}
	return true;
}

static const int I_BEGIN = 3;    // record 添字の範囲 [I_BEGIN, I_END](turn = i + 2 が 5~59)
static const int I_END   = 57;
static const int NP = plane_feat::NUM_PLANE;
static const int NS = plane_feat::NUM_STATE;

// 1 手番ぶんの学習データ
struct SideData
{
	vector<int32_t> st;     // 局面ごとに 10 面の状態番号(局面数 × 10)
	vector<float>   p;      // 目標の勝率(次に打つ側から見た値)
	vector<uint8_t> fold;   // その局面の試合が属する組(0..K_FOLD-1)
	vector<int>     count;  // 状態番号ごとの出現回数(面の数で数える)
	size_t size() const { return p.size(); }
};
static SideData g_data[2];
static const char *SIDE_NAME[2] = {"fir", "sec"};

// CSV の 1 行を整数の列にする(main_gd_both.cpp と同じく、区切り 1 文字を読み飛ばしながら読む)
static vector<int> parse_row(const string &line)
{
	vector<int> v;
	std::istringstream is(line);
	int ev;
	while(is >> ev)
	{
		v.push_back(ev);
		is.ignore();
	}
	return v;
}

static bool read_csv(const char *path, vector<vector<int> > &rows)
{
	std::ifstream ifs(path);
	if(!ifs) { cerr << "教師データを開けません: " << path << endl; return false; }
	string line;
	while(getline(ifs, line)) rows.push_back(parse_row(line));
	return true;
}

// 目標の勝率(main_gd_both.cpp:165-167 と同じ式)
static inline double target_p(const int teacher)
{
	if(teacher < -1840) return 0.99;
	if(teacher > 1840) return 0.01;
	return 1 - 1 / (1 + exp((double)-teacher / 400));
}

// 予測の勝率(main_gd_both.cpp:168-170 と同じ式)
static inline double predict_q(const double training)
{
	if(training < -1840) return 0.01;
	if(training > 1840) return 0.99;
	return 1 / (1 + exp(-training / 400));
}

// 学習の結果
struct TrainResult
{
	vector<double> w;          // 重み(実数)
	int    best_iter = 0;      // 確認用の損失が最小だった反復回数(交差検証のときだけ)
	double best_val  = 0;      // そのときの確認用の損失(1 局面あたり)
	double init_val  = 0;      // 学習前(初期値)の確認用の損失(1 局面あたり)
	double train_loss = 0;     // 最後の反復での学習用の損失(1 局面あたり)
	int    iters = 0;          // 実際に回した反復回数
};

// 1 手番ぶんの学習。
//   val_fold >= 0 : 交差検証。組 val_fold を確認用にして残りで学習し、確認用の損失が改善しなくなったら止める。
//   val_fold <  0 : 全局面で fixed_iters 回だけ学習する。
static TrainResult train(const SideData &d, const int val_fold, const int fixed_iters, const int side = -1)
{
	TrainResult r;
	const size_t n = d.size();
	vector<double> w(NS, 0.0), m(NS, 0.0), v(NS, 0.0), g(NS);
	if(INIT_RANDOM_RANGE > 0)
	{
		mt19937 gen(INIT_RANDOM_SEED);
		uniform_int_distribution<int> dist(-INIT_RANDOM_RANGE, INIT_RANDOM_RANGE);
		for(int s = 0; s < NS; s++) w[s] = dist(gen);
	}

	// 現在の重みで 損失(学習用 / 確認用)と勾配(学習用)を求める
	size_t n_train = 0, n_val = 0;
	for(size_t k = 0; k < n; k++) (d.fold[k] == val_fold ? n_val : n_train)++;
	auto pass = [&](double &loss_train, double &loss_val, const bool need_grad)
	{
		loss_train = loss_val = 0;
		if(need_grad) fill(g.begin(), g.end(), 0.0);
		for(size_t k = 0; k < n; k++)
		{
			const int32_t* const st = &d.st[k * NP];
			double training = 0;
			for(int j = 0; j < NP; j++) training += w[st[j]];
			const double p = d.p[k];
			const double q = predict_q(training);
			const double l = -p * log(q) - (1 - p) * log1p(-q);
			if(d.fold[k] == val_fold) loss_val += l;
			else
			{
				loss_train += l;
				if(need_grad)
				{
					const double e = q - p;
					for(int j = 0; j < NP; j++) g[st[j]] += e;
				}
			}
		}
	};

	const int max_iter = val_fold >= 0 ? MAX_ITER : fixed_iters;
	double lt = 0, lv = 0;
	double best_val = 1e300;
	int best_iter = 0;
	for(int it = 0; ; it++)
	{
		// it 回更新した後の重みを評価する(it = 0 は初期値)
		const bool last = it == max_iter;
		pass(lt, lv, !last);
		if(PROGRESS && side >= 0 && (it % PROGRESS_EVERY == 0 || last))   // --progress のときだけ(計算には影響しない)
		{
			#pragma omp critical(progress_out)
			{
				if(val_fold >= 0)
					printf("@@P cv side=%s fold=%d it=%d train=%.7f val=%.7f\n", SIDE_NAME[side], val_fold, it,
					       n_train ? lt / n_train : 0.0, n_val ? lv / n_val : 0.0);
				else
					printf("@@P final side=%s it=%d of=%d train=%.7f\n", SIDE_NAME[side], it, fixed_iters, n_train ? lt / n_train : 0.0);
				fflush(stdout);
			}
		}
		if(val_fold >= 0)
		{
			if(it == 0) r.init_val = n_val ? lv / n_val : 0;
			if(lv < best_val) { best_val = lv; best_iter = it; }
			if(it - best_iter >= PATIENCE || last) { r.iters = it; break; }
		}
		else if(last) { r.iters = it; break; }

		// Adam で 1 回更新する(勾配が 0 の重み = 学習用に出ない配置は動かない)
		const double c1 = 1 - pow(ADAM_BETA1, it + 1), c2 = 1 - pow(ADAM_BETA2, it + 1);
		for(int s = 0; s < NS; s++)
		{
			if(g[s] == 0 && m[s] == 0) continue;
			m[s] = ADAM_BETA1 * m[s] + (1 - ADAM_BETA1) * g[s];
			v[s] = ADAM_BETA2 * v[s] + (1 - ADAM_BETA2) * g[s] * g[s];
			w[s] -= LEARNING_RATE * (m[s] / c1) / (sqrt(v[s] / c2) + ADAM_EPS);
		}
	}
	r.best_iter = best_iter;
	r.best_val = n_val ? best_val / n_val : 0;
	r.train_loss = n_train ? lt / n_train : 0;
	r.w.swap(w);
	return r;
}

// 学習を始める前に OUTPUT_WEIGHTS_PATH を検査する(main_gd_both.cpp の check_output_path と同じ方針)。
//   ・同名のファイルが既にある -> 上書きしてよいか聞く。y 以外なら中止する。
//   ・無い                     -> 同じ場所へ一時ファイルを作れるかだけ確かめる。
static bool check_output_path(const char *path)
{
	FILE *fp = fopen(path, "rb");
	if(fp)
	{
		fclose(fp);
		cerr << endl;
		cerr << "出力先に同名のファイルがあります: " << path << endl;
		cerr << "上書きすると元の重みは失われます。" << endl;
		cerr << "上書きして実行しますか? [y/N]: " << flush;

		string ans;
		if(!getline(cin, ans))
		{
			cerr << endl << "入力を読めませんでした。安全側に倒して中止します。" << endl;
			return false;
		}
		const size_t a = ans.find_first_not_of(" \t\r\n");
		const size_t b = ans.find_last_not_of(" \t\r\n");
		ans = (a == string::npos) ? "" : ans.substr(a, b - a + 1);
		for(size_t i = 0; i < ans.size(); i++) ans[i] = (char)tolower((unsigned char)ans[i]);

		if(!(ans == "y" || ans == "yes"))
		{
			cerr << "中止しました。OUTPUT_WEIGHTS_PATH(main_gd_plane.cpp の設定部)を"
			     << "別の名前に変えてから実行し直してください。" << endl;
			return false;
		}
		cerr << "上書きして続行します。" << endl;
		return true;
	}

	const string probe = string(path) + ".writetest.tmp";
	FILE *wp = fopen(probe.c_str(), "wb");
	if(!wp)
	{
		cerr << endl;
		cerr << "出力先に書き込めません: " << path << endl;
		cerr << "フォルダが存在するか、パスの綴りを確認してください。" << endl;
		return false;
	}
	fclose(wp);
	remove(probe.c_str());
	cout << "output weights file = " << path << " (新規作成)" << endl;
	return true;
}

int main(int argc, char **argv)
{
	if(!parse_args(argc, argv)) return 2;

	//コンソールの出力コードページを UTF-8 に合わせる(日本語の文字化け対策)
	enable_utf8_console();

	// ===== 設定の検査 =====
	const int procs = omp_get_num_procs();
	if(THREAD_NUM < 1 || THREAD_NUM > procs)
	{
		cerr << "THREAD_NUM = " << THREAD_NUM << " は範囲外です(1 ~ " << procs << " = この PC の論理コア数)。" << endl;
		return 1;
	}
	if(K_FOLD < 2 || K_FOLD > 255) { cerr << "K_FOLD は 2 ~ 255 にしてください。" << endl; return 1; }
	if(strlen(WEIGHTS_NAME) > 31) { cerr << "WEIGHTS_NAME は 31 文字までです。" << endl; return 1; }
	if(OUTPUT_WEIGHTS_PATH[0] == 0) { cerr << "OUTPUT_WEIGHTS_PATH が空です。" << endl; return 1; }

	//重い処理に入る前に出力先を確かめる
	if(!check_output_path(OUTPUT_WEIGHTS_PATH)) return 1;

	init_lines();
	if(!plane_feat::init()) { cerr << "plane_feat::init に失敗しました(状態数の不一致)。" << endl; return 1; }

	// ===== 教師データの読み込み。試合数 = 行数 =====
	vector<vector<int> > evaluatesfir, evaluatessec, record;
	if(!read_csv(INPUT_FIRST_EVALUATE, evaluatesfir)) return 1;
	if(!read_csv(INPUT_SECOND_EVALUATE, evaluatessec)) return 1;
	if(!read_csv(INPUT_RECORD, record)) return 1;
	if(record.size() != evaluatesfir.size() || record.size() != evaluatessec.size())
	{
		cerr << "教師データの行数が一致しません: record " << record.size()
		     << " / first_evaluate " << evaluatesfir.size() << " / second_evaluate " << evaluatessec.size() << endl;
		return 1;
	}
	const int gameNum = (int)record.size();
	if(gameNum < K_FOLD) { cerr << "試合数(" << gameNum << ")が K_FOLD より少なすぎます。" << endl; return 1; }
	cout << "gameNum = " << gameNum << " (教師データの行数)" << endl;
	cout << "thread = " << THREAD_NUM << " / " << procs << ", K_FOLD = " << K_FOLD
	     << ", init = " << (INIT_RANDOM_RANGE > 0 ? "random" : "0") << ", name = " << WEIGHTS_NAME << endl;

	// ===== 試合を K 個の組に分ける(重ならない。組の大きさの差は 1 以内)=====
	vector<uint8_t> game_fold(gameNum);
	{
		vector<int> order(gameNum);
		for(int n = 0; n < gameNum; n++) order[n] = n;
		mt19937 gen(FOLD_SEED);
		shuffle(order.begin(), order.end(), gen);
		for(int k = 0; k < gameNum; k++) game_fold[order[k]] = (uint8_t)(k % K_FOLD);
	}

	// ===== 局面を作る =====
	long long cnt_total[2] = {}, cnt_not_leaf[2] = {}, cnt_no_teacher[2] = {};
	for(int s = 0; s < 2; s++) g_data[s].count.assign(NS, 0);
	for(int n = 0; n < gameNum; n++)
	{
		Board c;
		const vector<int> &rec = record[n];
		for(int i = 0; i < (int)rec.size() && i < 64; i++)
		{
			if(rec[i] >= INF) break;                      // 棋譜の終わり
			if(rec[i] < 0 || rec[i] >= 16) { cerr << "棋譜の値が不正です: 行 " << n + 1 << " 列 " << i + 1 << endl; return 1; }
			const int x = rec[i] % 4;
			const int y = 3 - (rec[i] / 4);
			if(c.get_cell(x, y, 3) != Cell::None) { cerr << "満杯の柱に置いています: 行 " << n + 1 << " 列 " << i + 1 << endl; return 1; }
			if(c.place(x, y) == State::End) break;        // 決着した局面は評価関数が呼ばれないので学習しない
			if(i < I_BEGIN || i > I_END) continue;

			const int s = (i & 1) ? 0 : 1;                // i 奇数 = 黒番の局面 = 先手用 / 偶数 = 白番の局面 = 後手用
			cnt_total[s]++;

			// 探索が葉評価を呼ぶ局面か(ai_player_pvs_inc_id2.hpp:192-202 と同一条件)。
			// place() が Me/You を入れ替えるので、この時点の c.Me は「次に指す側」。
			const unsigned long long hand = c.valid_move();
			if((hand & Board::reach(c.Me)) || (hand & Board::reach(c.You))) { cnt_not_leaf[s]++; continue; }

			// 教師値(main_gd_both.cpp と同じ向き。先手用は後手の探索値、後手用は先手の探索値)
			const vector<int> &tv = (s == 0) ? evaluatessec[n] : evaluatesfir[n];
			if(i / 2 >= (int)tv.size() || !(tv[i / 2] > -INF && tv[i / 2] < INF)) { cnt_no_teacher[s]++; continue; }

			SideData &d = g_data[s];
			for(int p = 0; p < NP; p++)
			{
				const int st = plane_feat::STATE_OF_IDX[plane_feat::index_naive(c.Me, c.You, p)];
				if(st < 0) { cerr << "葉の局面なのに状態番号が付きません(定義の不整合): 行 " << n + 1 << " 列 " << i + 1 << endl; return 1; }
				d.st.push_back(st);
				d.count[st]++;
			}
			d.p.push_back((float)target_p(tv[i / 2]));
			d.fold.push_back(game_fold[n]);
		}
	}

	cout << endl << "局面数(turn 5~59)" << endl;
	for(int s = 0; s < 2; s++)
	{
		cout << "  [" << SIDE_NAME[s] << "] 全 " << cnt_total[s] << " / 葉でない " << cnt_not_leaf[s]
		     << " / 教師値なし " << cnt_no_teacher[s] << " / 学習に使う " << g_data[s].size() << endl;
		if(g_data[s].size() == 0) { cerr << "学習に使える局面がありません。" << endl; return 1; }
	}

	cout << endl << "配置(状態番号)の出現回数の分布(全 " << NS << " 個、面の数で数える)" << endl;
	for(int s = 0; s < 2; s++)
	{
		long long b[6] = {};
		for(int st = 0; st < NS; st++)
		{
			const int c = g_data[s].count[st];
			b[c == 0 ? 0 : c == 1 ? 1 : c < 10 ? 2 : c < 100 ? 3 : c < 1000 ? 4 : 5]++;
		}
		cout << "  [" << SIDE_NAME[s] << "] 0 回 " << b[0] << " / 1 回 " << b[1] << " / 2~9 回 " << b[2]
		     << " / 10~99 回 " << b[3] << " / 100~999 回 " << b[4] << " / 1000 回以上 " << b[5] << endl;
	}

	omp_set_num_threads(THREAD_NUM);
	const auto t_start = chrono::steady_clock::now();
	auto elapsed = [&]() { return chrono::duration<double>(chrono::steady_clock::now() - t_start).count(); };

	// ===== K 分割交差検証(手番 2 × K 回。互いに独立なので同時に回す)=====
	cout << endl << "K 分割交差検証(損失は 1 局面あたりの交差エントロピー。初期値 0 なら学習前は ln 2 = 0.693147)" << endl;
	vector<TrainResult> cv(2 * K_FOLD);
	#pragma omp parallel for schedule(dynamic, 1)
	for(int job = 0; job < 2 * K_FOLD; job++)
	{
		const int s = job / K_FOLD, f = job % K_FOLD;
		cv[job] = train(g_data[s], f, 0, s);
		cv[job].w.clear();   // 交差検証の重みは使わない(反復回数だけを使う)
		#pragma omp critical
		{
			cout << "  [" << SIDE_NAME[s] << "] fold " << f << ": 確認用の損失 " << cv[job].init_val << " -> " << cv[job].best_val
			     << " (反復 " << cv[job].best_iter << " 回で最小、" << cv[job].iters << " 回で打ち切り)  " << elapsed() << " sec" << endl;
			if(PROGRESS) { cout << flush; printf("@@P cv_done side=%s fold=%d best_it=%d val=%.7f\n", SIDE_NAME[s], f, cv[job].best_iter, cv[job].best_val); fflush(stdout); }
		}
	}

	int final_iters[2] = {};
	double cv_mean[2] = {}, cv_init[2] = {};
	for(int s = 0; s < 2; s++)
	{
		double sum_iter = 0;
		int mn = INT_MAX, mx = 0;
		bool hit_limit = false;
		for(int f = 0; f < K_FOLD; f++)
		{
			const TrainResult &r = cv[s * K_FOLD + f];
			sum_iter += r.best_iter;
			cv_mean[s] += r.best_val / K_FOLD;
			cv_init[s] += r.init_val / K_FOLD;
			mn = min(mn, r.best_iter);
			mx = max(mx, r.best_iter);
			if(r.iters >= MAX_ITER) hit_limit = true;
		}
		final_iters[s] = (int)lround(sum_iter / K_FOLD);
		cout << "  [" << SIDE_NAME[s] << "] 確認用の損失の平均 " << cv_init[s] << " -> " << cv_mean[s]
		     << " / 最小になった反復回数 平均 " << final_iters[s] << " (最小 " << mn << " ~ 最大 " << mx << ")" << endl;
		if(hit_limit) cout << "  [" << SIDE_NAME[s] << "] 注意: MAX_ITER に達した回があります(まだ改善中の可能性。MAX_ITER を増やしてください)" << endl;
	}

	// ===== 全試合で学習し直す(反復回数 = 交差検証の平均)=====
	cout << endl << "全試合での学習" << endl;
	TrainResult fin[2];
	if(PROGRESS) { cout << flush; printf("@@P final_start\n"); fflush(stdout); }
	#pragma omp parallel for schedule(dynamic, 1)
	for(int s = 0; s < 2; s++)
	{
		fin[s] = train(g_data[s], -1, final_iters[s], s);
		if(PROGRESS)
		{
			#pragma omp critical(progress_out)
			{ printf("@@P final_done side=%s\n", SIDE_NAME[s]); fflush(stdout); }
		}
	}

	PlaneWeights W;
	W.set_zero(WEIGHTS_NAME);
	for(int s = 0; s < 2; s++)
	{
		long long nonzero = 0, clipped = 0, unseen_reset = 0;
		int mn = 0, mx = 0;
		for(int st = 0; st < NS; st++)
		{
			double v = fin[s].w[st];
			if(g_data[s].count[st] == 0) { if(v != 0) unseen_reset++; v = 0; }   // 教師データに出ない配置は 0
			long iv = lround(v);
			if(iv > 32767) { iv = 32767; clipped++; }
			if(iv < -32768) { iv = -32768; clipped++; }
			W.dense[PlaneWeights::dense_at(s, st)] = (int16_t)iv;
			if(iv) nonzero++;
			mn = min(mn, (int)iv);
			mx = max(mx, (int)iv);
		}
		cout << "  [" << SIDE_NAME[s] << "] 反復 " << fin[s].iters << " 回、学習用の損失 " << fin[s].train_loss
		     << " / 非 0 の重み " << nonzero << " 個、最小 " << mn << "、最大 " << mx;
		if(INIT_RANDOM_RANGE > 0) cout << " / 0 に戻した未出現の配置 " << unseen_reset << " 個";
		if(clipped) cout << " / int16 の範囲に丸めた重み " << clipped << " 個";
		cout << endl;
	}
	cout << "学習時間 " << elapsed() << " sec" << endl;

	string err;
	if(!W.save(OUTPUT_WEIGHTS_PATH, &err)) { cerr << "書き出しに失敗しました: " << err << endl; return 1; }
	cout << "wrote " << OUTPUT_WEIGHTS_PATH << " (name = " << WEIGHTS_NAME << ")" << endl;
	return 0;
}

// 立体四目並べ: 初手から N 手目までの「対称性を考慮して重複しない」手順を列挙する。
//
// 座標系・記法は code/main_alpha_pvs_eval_inc_tbl_id.cpp (= code/board.hpp, code/common.hpp) に準拠。
//   ・手は {x, y} (0-based, 0..3) の列指定。石は重力で z=0 から順に積まれる。
//   ・ビット位置は IDX(x,y,z) = x + y*4 + z*16。ライン定義 (76 本) は board.hpp の LINES を共有する。
//
// 対称性:
//   重力方向 (z) は不変でなければならないので、使えるのは xy 平面の二面体群 D4 (回転4 × 反転2 = 8通り) のみ。
//   2 つの手順は「N 手進めた局面 (先手石集合, 後手石集合) が D4 のいずれかで一致する」とき同一とみなす。
//   同値類ごとに辞書順最小の手順を代表として出力する。
//
// 合法性・除外条件:
//   (1) 1 列に積めるのは 4 個まで。満杯の列への着手を含む手順は非合法として除外する (5 手目以降で発生)。
//   (2) N 手到達時点で「手番側に即詰み (次の 1 手で四目完成) がある」手順は除外する。
//       = 相手のリーチを放置した手順を捨てる。6 手目の列挙で効く (7 手目に先手が勝つ配置を除く)。
//       N <= 5 では手番側の石が 2 個以下なので 3 個並びが作れず、この条件は何も除外しない (出力は不変)。
//   N <= 6 の範囲では既に四目が完成している局面は存在しない (各手番の石は最大 3 個) ので、
//   終局局面そのものの除外は不要。7 手目以降へ拡張する場合はここに終局判定の追加が必要。
//
// ビルド・実行 (引数 = 手数、既定 4):
//   g++ -std=c++17 -O2 unique_opening/gen_unique_openings.cpp -o unique_opening/gen_unique_openings
//   ./unique_opening/gen_unique_openings 4 > unique_opening/unique_openings_generated.txt
//   ./unique_opening/gen_unique_openings 5 > unique_opening/unique_openings_5.txt
//   ./unique_opening/gen_unique_openings 6 > unique_opening/unique_openings_6.txt

#include "../code/common.hpp"
#include "../code/board.hpp"

#include <cstdint>
#include <unordered_map>

static const int MAX_TURNS = 6;               // 四目完成が起こらない範囲 (各手番の石は最大 3 個)
static const int CELLS = SIZE * SIZE;         // 列 (x,y) の数 = 16
static const int LAYER = CELLS;               // 1 段 (z 固定) のビット数

static int TURNS = 4;                         // 実際に列挙する手数 (コマンドライン引数)

struct Position
{
	unsigned long long black, white;
	bool operator==(const Position& r) const { return black == r.black && white == r.white; }
};

struct PositionHash
{
	size_t operator()(const Position& p) const
	{
		return std::hash<unsigned long long>()(p.black * 0x9e3779b97f4a7c15uLL ^ p.white);
	}
};

// ---- D4 対称変換 -------------------------------------------------------------
// sym[s][col] = 変換後の列インデックス。段 (z) ごとの 16bit マスク変換表 layer_tbl に展開して高速化する。
static int sym[8][CELLS];
static vector<array<uint16_t, 8>> layer_tbl;   // layer_tbl[mask16][s]

static void init_sym()
{
	for (int flip = 0; flip < 2; flip++) for (int rot = 0; rot < 4; rot++)
	{
		const int s = flip * 4 + rot;
		for (int y = 0; y < SIZE; y++) for (int x = 0; x < SIZE; x++)
		{
			int nx = x, ny = y;
			if (flip) swap(nx, ny);                                   // 主対角線での反転
			for (int i = 0; i < rot; i++)                             // 90 度回転
			{
				const int tx = nx;
				nx = ny;
				ny = SIZE - 1 - tx;
			}
			sym[s][x + y * SIZE] = nx + ny * SIZE;
		}
	}

	layer_tbl.assign(1 << LAYER, {});
	for (int m = 0; m < (1 << LAYER); m++)
		for (int s = 0; s < 8; s++)
		{
			uint16_t r = 0;
			for (int c = 0; c < CELLS; c++) if (m >> c & 1) r |= uint16_t(1) << sym[s][c];
			layer_tbl[m][s] = r;
		}
}

static inline unsigned long long apply_sym(unsigned long long b, int s)
{
	unsigned long long r = 0;
	for (int z = 0; z < SIZE; z++)
		r |= (unsigned long long)layer_tbl[(b >> (z * LAYER)) & 0xffff][s] << (z * LAYER);
	return r;
}

// 局面の正準形 = 8 変換のうち (先手, 後手) の辞書順最小。
// 先手側で先に絞り込み、同値の変換についてのみ後手側を評価する。
static inline Position canonical(const Position& p)
{
	unsigned long long bb[8];
	unsigned long long bmin = ~0uLL;
	for (int s = 0; s < 8; s++)
	{
		bb[s] = apply_sym(p.black, s);
		if (bb[s] < bmin) bmin = bb[s];
	}
	unsigned long long wmin = ~0uLL;
	for (int s = 0; s < 8; s++) if (bb[s] == bmin)
	{
		const unsigned long long w = apply_sym(p.white, s);
		if (w < wmin) wmin = w;
	}
	return Position{bmin, wmin};
}

// ---- 即詰み判定 --------------------------------------------------------------
// cell を含むライン一覧 (3D 4x4x4 では 1 セルあたり最大 7 本)
static vector<vector<unsigned long long>> lines_through;

static void init_lines_through()
{
	lines_through.assign(BOARD_SIZE, {});
	for (int i = 0; i < LINES_NUM; i++)
		for (int idx = 0; idx < BOARD_SIZE; idx++)
			if (LINES[i] >> idx & 1) lines_through[idx].push_back(LINES[i]);
}

// 手番側 (石 3 個) が次の 1 手で四目を完成できるか。
// 石が 3 個なので「3 個が一直線」でなければリーチは存在せず、直線は高々 1 本 (相異なる 2 直線の共有点は 1 個以下)。
// avail = 各列の最上段の空きマス集合 (即着手可能なマス)。
static inline bool has_immediate_win(unsigned long long mover, unsigned long long other, unsigned long long avail)
{
	if (__builtin_popcountll(mover) < SIZE - 1) return false;
	assert(__builtin_popcountll(mover) == SIZE - 1);   // 石 4 個以上ではこの「高々 1 本」の論法が崩れる
	const int anchor = __builtin_ctzll(mover);
	for (unsigned long long line : lines_through[anchor])
	{
		if ((mover & line) != mover) continue;               // 3 個が同一ライン上にない
		const unsigned long long empty = line & ~(mover | other);
		if (empty & avail) return true;                      // 残り 1 マスが即着手可能 -> リーチ
	}
	return false;
}

// ---- 列挙 --------------------------------------------------------------------
static unordered_map<Position, array<int, MAX_TURNS>, PositionHash> rep;
static long long legal_count = 0, illegal_count = 0, lost_count = 0;
static int mv[MAX_TURNS];
static int height[CELLS];
static unsigned long long avail;               // 即着手可能なマス (各列の最上段の空き)
static Position cur;

// 手順中の 1 手は rank = x * SIZE + y で表す ({x,y} の辞書順 = rank の昇順。出力順を
// unique_openings.txt に合わせるため、列インデックス x + y * SIZE ではなくこちらを使う)。
#define RANK_X(r) ((r) / SIZE)
#define RANK_Y(r) ((r) % SIZE)
#define RANK_COL(r) (RANK_X(r) + RANK_Y(r) * SIZE)

// rank の昇順 (= {x,y} の辞書順) に深さ優先で全手順を生成する。
// この順序で最初に同値類へ到達した手順が、その類の辞書順最小の代表になる。
static void rec(int t)
{
	if (t == TURNS)
	{
		legal_count++;
		// 手番側 = 次に指す側。t 手指した後なので t が偶数なら先手番。
		const unsigned long long mover = (t % 2 == 0) ? cur.black : cur.white;
		const unsigned long long other = (t % 2 == 0) ? cur.white : cur.black;
		if (has_immediate_win(mover, other, avail)) { lost_count++; return; }

		const Position key = canonical(cur);
		if (rep.count(key)) return;
		array<int, MAX_TURNS> a{};
		for (int i = 0; i < TURNS; i++) a[i] = mv[i];
		rep.emplace(key, a);
		return;
	}
	for (int r = 0; r < CELLS; r++)
	{
		const int c = RANK_COL(r);
		if (height[c] == SIZE)                                       // その列は満杯 -> 非合法
		{
			long long pruned = 1;                                    // 打ち切った部分木の手順数
			for (int i = t + 1; i < TURNS; i++) pruned *= CELLS;
			illegal_count += pruned;
			continue;
		}
		const int z = height[c];
		const unsigned long long bit = BIT(RANK_X(r), RANK_Y(r), z);
		const unsigned long long up = (z + 1 < SIZE) ? BIT(RANK_X(r), RANK_Y(r), z + 1) : 0uLL;

		height[c]++;
		avail ^= bit | up;                                           // 置いたマスを外し 1 つ上を追加
		mv[t] = r;
		if (t % 2 == 0) cur.black |= bit; else cur.white |= bit;

		rec(t + 1);

		if (t % 2 == 0) cur.black ^= bit; else cur.white ^= bit;
		avail ^= bit | up;
		height[c]--;
	}
}

int main(int argc, char** argv)
{
	if (argc > 1) TURNS = atoi(argv[1]);
	if (TURNS < 1 || TURNS > MAX_TURNS)
	{
		cerr << "usage: " << argv[0] << " [turns 1.." << MAX_TURNS << "]" << endl;
		return 1;
	}

	init_lines();                       // board.hpp: LINES の構築
	init_lines_through();
	init_sym();

	rep.reserve(1 << 21);
	cur = {0uLL, 0uLL};
	for (int c = 0; c < CELLS; c++) avail |= 1uLL << c;   // 初期は全列の z=0
	rec(0);

	vector<array<int, MAX_TURNS>> out;
	out.reserve(rep.size());
	for (const auto& kv : rep) out.push_back(kv.second);
	sort(out.begin(), out.end());

	// 4 手版は既存の unique_opening/unique_openings.txt と同じ変数名を保つ。
	const string name = (TURNS == 4) ? "unique" : "unique" + to_string(TURNS);
	cout << "vector<vector<vector<int>>> " << name << " = {\n";
	for (const auto& a : out)
	{
		cout << "    {";
		for (int t = 0; t < TURNS; t++)
		{
			if (t) cout << ", ";
			cout << "{" << RANK_X(a[t]) << "," << RANK_Y(a[t]) << "}";
		}
		cout << "},\n";
	}
	cout << "};" << endl;

	long long all = 1;
	for (int i = 0; i < TURNS; i++) all *= CELLS;
	cerr << "turns                  : " << TURNS << endl;
	cerr << "all sequences          : " << all << endl;
	cerr << "illegal (column full)  : " << illegal_count << endl;
	cerr << "legal sequences        : " << legal_count << endl;
	cerr << "dropped (reach left)   : " << lost_count << endl;
	cerr << "surviving sequences    : " << legal_count - lost_count << endl;
	cerr << "unique openings        : " << out.size() << endl;
	return 0;
}

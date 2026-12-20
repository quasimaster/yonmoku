// c_t_leaf.cpp : 外側の探索 c_t_outer の子プロセス。葉を y48(または zs5)で解き、候補手をエンジンで並べる。
// 中身: c_t_y48.hpp(探索器 y48・zs5)
//       + code/ のエンジン(AIPlayerPVSIncID2。読むだけ)。
// build: python build.py
// 起動: c_t_leaf.exe --model core3|plane|none --weights <path> --leaf y48|zs5 --tt <bits>
// 標準入力 1 行 1 命令:
//   S <id> <手順> <秒>   「黒勝ちか」を解く → S <id> <1/0/-1> <節点> <秒> <手がかりの手 or ->
//        手がかり = 時間切れのとき、置換表で手番側にとっていちばん有望な子(黒番: 証明数最小、白番: 反証数最小)。順序づけだけに使う。
//   E <id> <手順> <深さ> → E <id> <手:値,...>(手番側に良い順。値は打ったあとの相手の評価で、小さいほど良い)
//   Q                     終了。標準入力が閉じても終了する(親が死んだとき)。
// エンジンの評価は「葉の局面の手番」で重み表を選ぶ(EvalFnCore3 / EvalFnPlane とも)。だから白の候補でも黒の候補でも同じ関数でよい。
#include <random>
static std::mt19937 g_eng_rng(1);
#define AI_RNG g_eng_rng
static int g_dE = 11;
inline int yon_depth_target_z(int turn, int){ return turn >= 35 && g_dE < 27 && g_dE >= 11 ? 27 : g_dE; } // 35 手目からは全読み
#define YON_DEPTH_TARGET(turn, level) yon_depth_target_z((turn), (level))
#include "../../../../code/common.hpp"
#include "../../../../code/board.hpp"
#include "../../../../code/player.hpp"
#include "../../../../code/game.hpp"
#include "../../../../code/tt2.hpp"
#include "../../../../code/board_inc2.hpp"
#include "../../../../code/ai_player_pvs_inc_id2.hpp"
#include "../../../../code/evaluate_core3.hpp"
#include "../../../../code/evaluate_plane.hpp"
#define P1_ABTT 21
#include "c_t_y48.hpp"
string exe_dir_u8(); vector<string> args_u8(); bool chdir_u8(const string&); unsigned long my_pid(); // c_t_win.cpp
static const char* HX = "0123456789abcdef";
struct Eng { virtual void go(Board& b) = 0; virtual ~Eng(){} };
static Game* GM = nullptr; struct Dummy : Player { pair<int,int> move(Board) override { return {0,0}; } };
template<class F> struct EngT : Eng { AIPlayerPVSIncID2<F> ai; EngT(F f) : ai(12, f, 21) { ai.set_game(GM); } void go(Board& b) override { ai.move(b); } };
static Eng* ENG = nullptr; static EvalWeightsCore2 WC; static PlaneWeights WP;
// 局面 seq(直前に mover が打った)を、次の手番側から見た値で返す
static int scoreChild(u64 me, u64 you){
	if (lastDone(you)) return -1000000000;           // 直前の手で四目完成
	u64 occ = me | you, mv = (occ << 16 | 0xffffull) & ~occ; if (!mv) return 0;
	for (u64 t = mv; t; t &= t - 1) if (wins(me | (t & -t), __builtin_ctzll(t))) return 1000000000; // 相手に即勝ち
	Board b; b.Me = me; b.You = you; int st = __builtin_popcountll(occ); int turn = st + 1; int* slot = turn & 1 ? &GM->evaluatesfir_tmp[(turn + 1) / 2] : &GM->evaluatessec_tmp[turn / 2];
	*slot = 0; ENG->go(b); return *slot; }
int main(){
	vector<string> a = args_u8(); int argc = (int)a.size();
	string model = "none", weights, leaf = "y48", tt = "22";
	for (int i = 1; i + 1 < argc; i += 2){ if (a[i] == "--model") model = a[i+1]; else if (a[i] == "--weights") weights = a[i+1]; else if (a[i] == "--leaf") leaf = a[i+1]; else if (a[i] == "--tt") tt = a[i+1]; else { printf("ERR unknown option %s\n", a[i].c_str()); return 2; } }
	bool y = leaf == "y48"; if (!y && leaf != "zs5"){ puts("ERR leaf"); return 2; }
	// 環境からの混入を防ぐため、使う設定を全部ここで決める
	for (const char* v : {"ZS_CF","ZS_DRMAX","ZS_DLVL","ZS_DLIM","ZS_CFDPRE","ZS_LAZY","ZS_CFNEC","ZS_DNEC","ZS_NOSTORELEAF","ZS_INIT","ZS_REFATLAS","P1_LA","P1_NMV","P1_CFG","P1_VCFBUD","P1_VCFTB","P1_VCFTIME","P1_VCT","P1_ABVCF"}) _putenv((string(v) + "=").c_str());
	_putenv("ZS_D=1"); _putenv("ZS_DFROM=21"); _putenv(y ? "P1_VCF=3" : "P1_VCF=0");
	init_lines(); init_sq_lines(); init_eval_tbl2();
	for (int l = 0; l < LINES_NUM; l++) for (int c = 0; c < 64; c++) if (LINES[l] >> c & 1) CL[c][NCL[c]++] = LINES[l];
	init_sym(); AB::init(); CFL::init(); LEAF::init(); VC::init(); VT::init(); PN::DLZ = PN::ABLZ = y ? 1 : 0; PN::LEAFAB = 40; PN::ABBUD = 10000; PN::init(atoi(tt.c_str()));
	string dir = exe_dir_u8();
	string ap = dir + "/../../../../weights/endgame/atlas_canonical_compact_e8.bin";
	try { ATLAS = new earlier::CompactAtlas(ap.c_str()); } catch (exception& e){ fprintf(stderr, "atlas: %s\n", e.what()); ATLAS = nullptr; }
	if (model != "none"){ static Dummy d1, d2; GM = new Game(&d1, &d2, false, {}); string err; size_t p = weights.find_last_of("\\/"); string base = p == string::npos ? weights : weights.substr(p + 1);
		if (p != string::npos && !chdir_u8(weights.substr(0, p))){ puts("ERR weights dir"); return 3; } // 重みの読み込みは fopen(CP932)なので、フォルダへ移ってから名前だけで開く
		if (model == "core3"){ if (!WC.load(base, &err)){ printf("ERR %s\n", err.c_str()); return 3; } ENG = new EngT<EvalFnCore3>(EvalFnCore3{&WC, false}); }
		else if (model == "plane"){ if (!WP.load(base, &err)){ printf("ERR %s\n", err.c_str()); return 3; } ENG = new EngT<EvalFnPlane>(EvalFnPlane{&WP}); }
		else { puts("ERR model"); return 2; } }
	printf("READY atlas=%d model=%s leaf=%s tt=%s pid=%lu\n", ATLAS ? 1 : 0, model.c_str(), leaf.c_str(), tt.c_str(), my_pid()); fflush(stdout);
	char line[512]; while (fgets(line, sizeof line, stdin)){
		char id[32], seq[128]; double x;
		if (line[0] == 'Q') break;
		if (line[0] == 'S' && sscanf(line + 1, "%31s %127s %lf", id, seq, &x) == 3){
			u64 me, you; if (!parse(seq, me, you)){ printf("S %s -9 0 0 -\n", id); fflush(stdout); continue; }
			u64 n0 = PN::nodes = 0; (void)n0; PN::timeout = false; auto t0 = chrono::steady_clock::now(); PN::deadline = t0 + chrono::microseconds((long long)(x * 1e6));
			int r = PN::prove(me, you, 0, ~0ull >> 1); double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count(); char h = '-';
			if (r == -1){ int st = __builtin_popcountll(me | you); bool black = !(st & 1); u64 occ = me | you; u32 best = PN::INF; PN::ATT = 0;
				for (int c = 0; c < 16; c++){ int z = 0; while (z < 4 && (occ >> (c + 16 * z) & 1)) z++; if (z == 4) continue; u64 p, q; canon(you, me | 1ull << (c + 16 * z), p, q); u32 pn = 1, dn = 1;
					if (PN::lookup(p, q, pn, dn)){ u32 k = black ? pn : dn; if (k < best){ best = k; h = HX[c]; } } } }
			printf("S %s %d %llu %.3f %c\n", id, r, PN::nodes, sec, h); fflush(stdout); }
		else if (line[0] == 'E' && ENG && sscanf(line + 1, "%31s %127s %lf", id, seq, &x) == 3){
			u64 me, you; if (!parse(seq, me, you)){ printf("E %s -\n", id); fflush(stdout); continue; } g_dE = (int)x; u64 occ = me | you; vector<pair<int,int>> sc;
			for (int c = 0; c < 16; c++){ int z = 0; while (z < 4 && (occ >> (c + 16 * z) & 1)) z++; if (z == 4) continue; sc.push_back({scoreChild(you, me | 1ull << (c + 16 * z)), c}); }
			stable_sort(sc.begin(), sc.end()); printf("E %s ", id); for (size_t i = 0; i < sc.size(); i++) printf("%s%c:%d", i ? "," : "", HX[sc[i].second], sc[i].first); printf("%s\n", sc.empty() ? "-" : ""); fflush(stdout); }
		else { puts("ERR command"); fflush(stdout); }
	}
	return 0; }

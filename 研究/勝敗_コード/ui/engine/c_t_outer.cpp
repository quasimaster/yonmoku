// c_t_outer.cpp : 両側の外側の探索(証明木)。
//   goal=black   : 「黒勝ち」を示す。  選ぶ側 = 黒(候補の手だけ)、相手 = 白(全合法手)
//   goal=notblack: 「黒勝ちでない(白が負けない)」を示す。選ぶ側 = 白(候補の手だけ)、相手 = 黒(全合法手)
// 葉は子プロセス c_t_leaf.exe(y48/zs5、問いは「黒勝ちか」)。親は木の管理だけをする(ほとんど計算しない)。
// build: python build.py
// 節点の状態(目標から見て): 0 NEW / 1 直接解で未決・未展開 / 2 展開済み / 3 目標が成立(厳密) / 4 目標の逆が厳密 / 5 候補の範囲で消えた(X。厳密でない)
// 厳密さの規則:
//   3 = 葉の厳密な結果、四目完成、または 選ぶ側の 1 手が 3、相手側の全合法手が 3。
//   4 = 葉の厳密な結果、四目完成・盤が埋まる、または 選ぶ側の【全合法手】が 4、相手側の 1 手が 4。
//   5 = 選ぶ側の候補が全部 4 か 5 で、4 と言えないとき。相手側は子に 5 があり 4 が無いとき。
#define WIN32_LEAN_AND_MEAN
#define NOMINMAX
#include <windows.h>
#include <algorithm>
#include <cmath>
#include <cstdarg>
#include <cstdio>
#include <array>
#include <cstring>
#include <ctime>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std; typedef unsigned long long u64;
wstring w16(const string&); string exe_dir_u8(); vector<string> args_u8();
static const double INFV = 1e300; static const char* HX = "0123456789abcdef";
static int hv(char ch){ return ch >= '0' && ch <= '9' ? ch - '0' : ch >= 'a' && ch <= 'f' ? ch - 'a' + 10 : -1; }
static double now(){ static LARGE_INTEGER f, s; LARGE_INTEGER t; if (!f.QuadPart){ QueryPerformanceFrequency(&f); QueryPerformanceCounter(&s); } QueryPerformanceCounter(&t); return double(t.QuadPart - s.QuadPart) / f.QuadPart; }
// ---------------- 盤 ----------------
static vector<u64> LN; static void initLines(){ for (int x = 0; x < 4; x++) for (int y = 0; y < 4; y++) for (int z = 0; z < 4; z++) for (int d = 0; d < 27; d++){ int a = d % 3 - 1, b = d / 3 % 3 - 1, c = d / 9 - 1; if (!a && !b && !c) continue; u64 m = 0; bool ok = true; for (int i = 0; i < 4; i++){ int p = x + i * a, q = y + i * b, r = z + i * c; if (p < 0 || p > 3 || q < 0 || q > 3 || r < 0 || r > 3){ ok = false; break; } m |= 1ull << (p + 4 * q + 16 * r); } if (ok) LN.push_back(m); } sort(LN.begin(), LN.end()); LN.erase(unique(LN.begin(), LN.end()), LN.end()); }
static bool won(u64 s){ for (u64 l : LN) if ((s & l) == l) return true; return false; }
struct Pos { u64 b = 0, w = 0; int n = 0; bool ok = true; int h(int c) const { u64 o = b | w; int z = 0; while (z < 4 && (o >> (c + 16 * z) & 1)) z++; return z; } };
static Pos mk(const string& s){ Pos p; for (char ch : s){ int c = hv(ch); if (c < 0 || p.h(c) > 3 || won(p.b) || won(p.w)){ p.ok = false; return p; } (p.n & 1 ? p.w : p.b) |= 1ull << (c + 16 * p.h(c)); p.n++; } return p; }
static u64 tf(u64 b, int s){ u64 r = 0; while (b){ int q = __builtin_ctzll(b); b &= b - 1; int x = q & 3, y = q >> 2 & 3; if (s & 4) swap(x, y); if (s & 1) x = 3 - x; if (s & 2) y = 3 - y; r |= 1ull << (x + 4 * y + (q & 48)); } return r; }
typedef pair<u64,u64> Key; static Key canon(const Pos& p){ Key k{p.b, p.w}; for (int s = 1; s < 8; s++) k = min(k, Key{tf(p.b, s), tf(p.w, s)}); return k; }
static int winMove(const Pos& p, bool black){ u64 me = black ? p.b : p.w; for (int c = 0; c < 16; c++){ int z = p.h(c); if (z < 4 && won(me | 1ull << (c + 16 * z))) return c; } return -1; }
// ---------------- 設定 ----------------
static string ROOT, DIR, MODEL = "plane", WEIGHTS, LEAF = "y48"; static bool GB = true; static double SEC = 3600; static int MAXW = 1, K = 3, TT = 22, ENGD = 11, DEEP = 26; static vector<string> KNOWN;
static double T0 = 10, T0DEEP = 15, TLONG = 60, TX = 5, RT1 = 8, RTMUL = 4, RTMAX = 1800, FBASE = 2;
static FILE* RESF = nullptr; static FILE* LOGF = nullptr; static FILE* wopen(const string& p, const wchar_t* m){ return _wfopen(w16(p).c_str(), m); }
static void logf_(const char* f, ...){ if (!LOGF) return; time_t t = time(nullptr); char b[32]; strftime(b, 32, "%m-%d %H:%M:%S", localtime(&t)); fprintf(LOGF, "%s [%.0fs] ", b, now()); va_list a; va_start(a, f); vfprintf(LOGF, f, a); va_end(a); fputc('\n', LOGF); fflush(LOGF); }
// ---------------- 記録 ----------------
struct RR { int r; u64 nodes; double sec, tl; bool inRes; }; static map<Key, RR> RES; static map<Key, double> FAILT; static map<pair<u64,u64>, string> CAND; static set<Key> DEADX; static string CONFLICT; static u64 totNodes = 0, leavesSolved = 0;
static void addRes(const string& s, const Key& k, int r, u64 nd, double sec, double tl, bool inRes){ if (r == 0 || r == 1){ auto it = RES.find(k); if (it != RES.end() && it->second.r != r){ CONFLICT = "result conflict at " + s; logf_("CONFLICT %s: %d と %d", s.c_str(), it->second.r, r); } if (it == RES.end()) RES[k] = {r, nd, sec, tl, inRes}; else it->second.inRes |= inRes; } else { double& f = FAILT[k]; f = max(f, tl); } }
static void writeR(const string& s, int r, u64 nd, double sec, double tl){ fprintf(RESF, "R %s %d %llu %.3f %.3f\n", s.c_str(), r, nd, sec, tl); fflush(RESF); }
static bool validSeq(const string& s, Pos& p){ p = mk(s); return p.ok; }
// 完成した行(改行つき)だけを読む。own なら、途中で切れた最後の行を切り落とす
static void loadRes(const string& path, bool own, long xcFrom){
	FILE* f = wopen(path, L"rb"); if (!f){ if (!own) logf_("既知の結果を開けない: %s", path.c_str()); return; } string all; char buf[65536]; size_t g; while ((g = fread(buf, 1, sizeof buf, f)) > 0) all.append(buf, g); fclose(f);
	size_t e = all.rfind('\n'); size_t good = e == string::npos ? 0 : e + 1; if (own && good < all.size()){ logf_("results.res の末尾の切れた行 %d バイトを捨てる", (int)(all.size() - good)); HANDLE h = CreateFileW(w16(path).c_str(), GENERIC_WRITE, 0, nullptr, OPEN_EXISTING, 0, nullptr); if (h != INVALID_HANDLE_VALUE){ LARGE_INTEGER li; li.QuadPart = (long long)good; SetFilePointerEx(h, li, nullptr, FILE_BEGIN); SetEndOfFile(h); CloseHandle(h); } }
	size_t p = 0; int nr = 0, nx = 0; while (p < good){ size_t q = all.find('\n', p); string L = all.substr(p, q - p); size_t at = p; p = q + 1; char a[256], b[64]; int r; u64 nd; double s, tl; Pos ps;
		if (L[0] == 'R' && sscanf(L.c_str(), "R %255s %d %llu %lf %lf", a, &r, &nd, &s, &tl) == 5){ string sq = !strcmp(a, "-") ? "" : a; if ((r == 0 || r == 1 || r == -1) && validSeq(sq, ps)){ if (r == -1 && !own) continue; addRes(sq, canon(ps), r, nd, s, tl, own); nr++; } }
		else if (own && (long)at >= xcFrom && L[0] == 'X' && sscanf(L.c_str(), "X %255s", a) == 1){ if (validSeq(!strcmp(a, "-") ? "" : a, ps)){ DEADX.insert(canon(ps)); nx++; } }
		else if (own && (long)at >= xcFrom && L[0] == 'C' && sscanf(L.c_str(), "C %255s %63s", a, b) == 2){ if (validSeq(!strcmp(a, "-") ? "" : a, ps)) CAND[{ps.b, ps.w}] = b; } }
	logf_("読み込み %s: R %d 行、X %d 行", path.c_str(), nr, nx); }
// ---------------- 木 ----------------
struct Nd { string seq; Pos p; Key k; int st = 0; double pn = 1, dn = 1; bool ch = false; vector<int> kid; string mv; bool leaf = false, term = false, solving = false, xl = false, outDone = false; double tried = 0, spent = 0; char hint = '-'; vector<int> out; string outmv; };
static vector<Nd> N; static map<Key, int> IDX;
static double F(int n){ return n >= 30 ? 1.0 : pow(FBASE, (30 - n) / 2.0); }
static double t0of(int n){ return n >= DEEP ? T0DEEP : T0; }
static void setSt(Nd& d, int st){ d.st = st; if (st == 3){ d.pn = 0; d.dn = INFV; } else if (st == 4 || st == 5){ d.pn = INFV; d.dn = 0; } }
static string show(const string& s){ return s.empty() ? "-" : s; }
static bool seenBlack(const Pos& p){ return !(p.n & 1); }
static int getNode(const string& s, double prior){
	Pos p = mk(s); Key k = canon(p); if (!p.ok){ // ok=false は四目完成後の手だけで起きうる(呼び出し側で防いでいる)
		logf_("内部エラー: 不正な手順 %s", s.c_str()); ExitProcess(9); }
	auto it = IDX.find(k); if (it != IDX.end()) return it->second;
	Nd d; d.seq = s; d.p = p; d.k = k; d.pn = prior; d.ch = seenBlack(p) == GB;
	bool bw = won(p.b), ww = won(p.w);
	if (bw || ww || p.n == 64){ d.term = true; setSt(d, bw == GB ? 3 : 4); }
	else { bool mover = seenBlack(p); int wm = winMove(p, mover); auto r = RES.find(k);
		if (wm >= 0) setSt(d, mover == GB ? 3 : 4);                        // 手番側に即勝ち(木を書くときに M 行を 1 つ出す)
		else if (r != RES.end() && !(GB && !d.ch && r->second.r == 1)){ d.leaf = true; setSt(d, (r->second.r == 1) == GB ? 3 : 4); } // goal=black の白番の「黒勝ち」は、検査器 check_C.py が白番の葉を認めないので葉にせず展開する
		else { auto f = FAILT.find(k); if (f != FAILT.end()) d.tried = f->second; if (DEADX.count(k)){ d.xl = true; setSt(d, 5); } else if (d.ch && d.tried >= t0of(p.n)){ d.st = 1; d.pn = F(p.n); } } }
	N.push_back(d); IDX[k] = (int)N.size() - 1; return (int)N.size() - 1; }
static void logX(int i){ Nd& d = N[i]; if (d.xl) return; d.xl = true; DEADX.insert(d.k); fprintf(RESF, "X %s\n", show(d.seq).c_str()); fflush(RESF); }
static void recompute(int i){ Nd& d = N[i]; if (d.st != 2) return;
	if (d.ch){ double m = INFV, s = 0; for (int j : d.kid){ m = min(m, N[j].pn); s += N[j].dn; } if (m == 0) setSt(d, 3); else { d.pn = m; d.dn = min(s, 1e299); } }  // 尽きたとき(m = INF)の扱いは pick で行う
	else { double s = 0, m = INFV; bool ex = false, dead = false; for (int j : d.kid){ if (N[j].st == 4) ex = true; else if (N[j].st == 5) dead = true; else if (N[j].pn >= INFV) dead = dead || false, m = min(m, N[j].dn); else s += N[j].pn, m = min(m, N[j].dn); }
		bool all3 = true; for (int j : d.kid) if (N[j].st != 3) all3 = false;
		if (ex) setSt(d, 4); else if (dead){ setSt(d, 5); logX(i); } else if (all3) setSt(d, 3); else { d.pn = max(s, 1e-9); d.dn = m; } } }
static void expandOpp(int i){ string s = N[i].seq; Pos p = N[i].p; vector<int> kid; string mv; for (int c = 0; c < 16; c++) if (p.h(c) < 4){ kid.push_back(getNode(s + HX[c], 1)); mv += HX[c]; } N[i].kid = kid; N[i].mv = mv; N[i].st = 2; recompute(i); }
static void expandCh(int i, const string& cs){ string s = N[i].seq; int n = N[i].p.n; vector<int> kid; string mv; int r = 0; for (char c : cs) if (hv(c) >= 0 && N[i].p.h(hv(c)) < 4 && mv.find(c) == string::npos){ kid.push_back(getNode(s + c, F(n + 2) * (1.5 + r++))); mv += c; } N[i].kid = kid; N[i].mv = mv; N[i].st = 2; recompute(i); }
static void setCand(int i, const string& cs){ CAND[{N[i].p.b, N[i].p.w}] = cs; fprintf(RESF, "C %s %s\n", show(N[i].seq).c_str(), cs.c_str()); fflush(RESF); }
// ---------------- 仕事 ----------------
static int LEAFMIN = 0; // 試験用: この石数未満の局面は直接解をしない
struct Task { char ty = 0; int node = -1; int depth = 0; string seq; double sec = 0; vector<int> path; int out = -1; }; // ty: S 直接解、O 候補外の手の直接解、E 候補づくり
static double LIMIT; static bool again;
static bool finish(int i, Task& t, vector<int>& path, char ty, double sec, int out = -1){ t.ty = ty; t.node = i; t.sec = sec; t.path = path; t.out = out; t.seq = out >= 0 ? N[out].seq : N[i].seq; N[i].solving = true; return true; }
static bool pick(int i, Task& t, vector<int>& path, set<int>& seen){
	if (N[i].st >= 3) return false;
	if (N[i].st == 2) recompute(i);
	if (N[i].st >= 3){ again = true; return false; }
	if (seen.count(i)) return false;
	seen.insert(i); path.push_back(i); bool ok = false;
	if (N[i].ch){
		if (N[i].st == 0 && N[i].p.n < LEAFMIN){ N[i].st = 1; N[i].pn = F(N[i].p.n); again = true; }
		else if (N[i].st == 0){ if (!N[i].solving) ok = finish(i, t, path, 'S', t0of(N[i].p.n)); }
		else if (N[i].st == 1){ if (!N[i].solving){ string cs; auto c = CAND.find({N[i].p.b, N[i].p.w}); int th = winMove(N[i].p, !seenBlack(N[i].p));
				if (th >= 0) cs = string(1, HX[th]); else if (c != CAND.end()) cs = c->second;
				if (!cs.empty()){ expandCh(i, cs); again = true; } else ok = finish(i, t, path, 'E', ENGD); } }
		else { Nd& d = N[i];
			if (d.pn >= INFV){ // 候補が尽きた
				if (!d.solving){
					if (d.tried < TLONG && TLONG > 0 && d.p.n >= LEAFMIN) ok = finish(i, t, path, 'S', TLONG);
					else { bool allx = true; for (int j : d.kid) if (N[j].st != 4) allx = false;
						if (!allx){ setSt(d, 5); logX(i); again = true; }
						else { // 候補は全部厳密に駄目。候補外の手を短い直接解で片付ける
							if (d.out.empty() && !d.outDone){ string s = d.seq; Pos p = d.p; string have = d.mv; vector<int> o; string om; for (int c = 0; c < 16; c++) if (p.h(c) < 4 && have.find(HX[c]) == string::npos){ o.push_back(getNode(s + HX[c], 1)); om += HX[c]; } N[i].out = o; N[i].outmv = om; N[i].outDone = true; }
							Nd& e = N[i]; int todo = -1; bool unk = false; int win = -1; for (size_t q = 0; q < e.out.size(); q++){ int j = e.out[q]; auto rr = RES.find(N[j].k); bool bwin = rr != RES.end() && rr->second.r == 1;
								if (N[j].st == 4) continue; if (N[j].st == 3 || (GB && bwin)){ win = (int)q; break; } auto f = FAILT.find(N[j].k); if (N[j].p.n < LEAFMIN || (f != FAILT.end() && f->second >= TX)) unk = true; else if (todo < 0) todo = j; }
							if (win >= 0){ char mv = e.outmv[win]; logf_("候補外の手 %s%c が成立。候補に足す", e.seq.c_str(), mv); int j = e.out[win]; e.kid.push_back(j); e.mv += mv; e.out.erase(e.out.begin() + win); e.outmv.erase(win, 1); setCand(i, e.mv); recompute(i); again = true; }
							else if (unk && (i != 0 || todo < 0)){ setSt(e, 5); logX(i); again = true; }       // 1 つでも片付かなければ厳密ではない
							else if (todo >= 0) ok = finish(i, t, path, 'O', TX, todo);
							else { setSt(e, 4); logf_("全合法手が厳密に駄目: %s", e.seq.c_str()); again = true; } } } } }
			else {
				double tried = d.tried, nx = max(T0 * RT1, RTMUL * tried); nx = min(nx, d.p.n <= 14 ? min(RTMAX, 320.0) : RTMAX);
				if (!d.solving && d.p.n >= LEAFMIN && nx > tried * 1.5 && d.spent >= nx && LIMIT - now() >= nx + 5) ok = finish(i, t, path, 'S', nx);  // 再試行(時間を 4 倍ずつ増やす)
				else { vector<pair<double,int>> o; for (int j : d.kid) if (N[j].st < 3) o.push_back({N[j].pn, j}); stable_sort(o.begin(), o.end()); for (auto& x : o) if (pick(x.second, t, path, seen) || again){ ok = t.ty != 0; break; } } } } }
	else {
		if (N[i].st == 0){ expandOpp(i); again = true; }
		else { vector<pair<double,int>> o; for (int j : N[i].kid) if (N[j].st < 3) o.push_back({N[j].st == 0 && N[j].ch ? -INFV : -N[j].pn, j}); stable_sort(o.begin(), o.end()); for (auto& x : o) if (pick(x.second, t, path, seen) || again){ ok = t.ty != 0; break; } } }
	if (!ok && !again) path.pop_back();
	return ok; }
// ---------------- 子プロセス ----------------
struct Worker { HANDLE proc = nullptr, in = nullptr, out = nullptr; DWORD pid = 0; bool ready = false, busy = false; string buf; Task t; double t0 = 0; int id = 0; }; static vector<Worker> W; static HANDLE JOB = nullptr; static int crashes = 0, crashRun = 0;
static void killW(Worker& w){ if (w.proc){ TerminateProcess(w.proc, 1); WaitForSingleObject(w.proc, 5000); CloseHandle(w.proc); CloseHandle(w.in); CloseHandle(w.out); } if (w.busy) N[w.t.node].solving = false; int id = w.id; w = Worker(); w.id = id; }
static bool spawn(Worker& w){
	SECURITY_ATTRIBUTES sa{sizeof sa, nullptr, TRUE}; HANDLE r1, w1, r2, w2; if (!CreatePipe(&r1, &w1, &sa, 0) || !CreatePipe(&r2, &w2, &sa, 1 << 16)) return false; SetHandleInformation(w1, HANDLE_FLAG_INHERIT, 0); SetHandleInformation(r2, HANDLE_FLAG_INHERIT, 0);
	HANDLE nul = CreateFileW(L"NUL", GENERIC_WRITE, FILE_SHARE_READ | FILE_SHARE_WRITE, &sa, OPEN_EXISTING, 0, nullptr);
	string ex = exe_dir_u8() + "\\c_t_leaf.exe"; string cl = "\"" + ex + "\" --model " + MODEL + " --weights \"" + WEIGHTS + "\" --leaf " + LEAF + " --tt " + to_string(TT); wstring wc = w16(cl); vector<wchar_t> cb(wc.begin(), wc.end()); cb.push_back(0);
	STARTUPINFOEXW sx{}; STARTUPINFOW& si = sx.StartupInfo; si.cb = sizeof sx; si.dwFlags = STARTF_USESTDHANDLES; si.hStdInput = r1; si.hStdOutput = w2; si.hStdError = nul; PROCESS_INFORMATION pi{};
	// 作成と同時に job に入れる(PROC_THREAD_ATTRIBUTE_JOB_LIST = 13 | 入力 0x20000)。作ってから入れると、その間に親が殺されたとき孤児が残る
	SIZE_T az = 0; InitializeProcThreadAttributeList(nullptr, 1, 0, &az); vector<char> ab(az); sx.lpAttributeList = (LPPROC_THREAD_ATTRIBUTE_LIST)ab.data(); HANDLE jl[1] = {JOB};
	BOOL ok = InitializeProcThreadAttributeList(sx.lpAttributeList, 1, 0, &az) && UpdateProcThreadAttribute(sx.lpAttributeList, 0, 0x0002000D, jl, sizeof jl, nullptr, nullptr);
	if (ok) ok = CreateProcessW(w16(ex).c_str(), cb.data(), nullptr, nullptr, TRUE, EXTENDED_STARTUPINFO_PRESENT | CREATE_NO_WINDOW, nullptr, nullptr, &si, &pi); DWORD er = GetLastError(); DeleteProcThreadAttributeList(sx.lpAttributeList); CloseHandle(r1); CloseHandle(w2); CloseHandle(nul);
	if (!ok){ logf_("葉を作れない (%lu)", er); CloseHandle(w1); CloseHandle(r2); return false; }
	CloseHandle(pi.hThread); w.proc = pi.hProcess; w.pid = pi.dwProcessId; w.in = w1; w.out = r2; w.ready = false; w.buf.clear(); w.t0 = now(); logf_("葉のプロセスを起動 pid=%lu", w.pid); return true; }
static bool sendW(Worker& w, const string& s){ DWORD n; return WriteFile(w.in, s.data(), (DWORD)s.size(), &n, nullptr) && n == s.size(); }
static bool readLine(Worker& w, string& L, bool& dead){ dead = false; while (true){ size_t q = w.buf.find('\n'); if (q != string::npos){ L = w.buf.substr(0, q); w.buf.erase(0, q + 1); if (!L.empty() && L.back() == '\r') L.pop_back(); return true; } DWORD av = 0; if (!PeekNamedPipe(w.out, nullptr, 0, nullptr, &av, nullptr)){ dead = true; return false; } if (!av){ if (WaitForSingleObject(w.proc, 0) == WAIT_OBJECT_0) dead = true; return false; } char b[4096]; DWORD g = 0; if (!ReadFile(w.out, b, min<DWORD>(av, 4096), &g, nullptr) || !g){ dead = true; return false; } w.buf.append(b, g); } }
static void assign(Worker& w, const Task& t){ w.t = t; w.busy = true; w.t0 = now(); char b[300]; if (t.ty == 'E') snprintf(b, sizeof b, "E %d %s %d\n", w.id, show(t.seq).c_str(), (int)t.sec); else snprintf(b, sizeof b, "S %d %s %.3f\n", w.id, show(t.seq).c_str(), t.sec); sendW(w, b); }
static void recPath(const vector<int>& path, double dt, int reset){ for (int k : path) N[k].spent += dt; if (reset >= 0) N[reset].spent = 0; for (int q = (int)path.size() - 1; q >= 0; q--) recompute(path[q]); }
static void done(Worker& w, const string& L){ Task t = w.t; double dt = now() - w.t0; w.busy = false; N[t.node].solving = false; crashRun = 0;
	if (t.ty == 'E'){ char id[16], b[600]; string cs; if (sscanf(L.c_str(), "E %15s %599s", id, b) == 2){ string s = b; for (size_t p = 0; p < s.size() && (int)cs.size() < K;){ cs += s[p]; size_t q = s.find(',', p); if (q == string::npos) break; p = q + 1; } } char h = N[t.node].hint; if (h != '-' && cs.find(h) == string::npos) cs = h + cs; if (hv(cs.empty() ? '-' : cs[0]) < 0){ logf_("候補が空: %s", L.c_str()); cs = ""; for (int c = 0; c < 16; c++) if (N[t.node].p.h(c) < 4) cs += HX[c]; } setCand(t.node, cs); recPath(t.path, dt, -1); return; }
	char id[16], h[8]; int r; u64 nd; double sec; if (sscanf(L.c_str(), "S %15s %d %llu %lf %7s", id, &r, &nd, &sec, h) != 5 || r < -1 || r > 1){ logf_("葉の返事がおかしい: %s", L.c_str()); CONFLICT = "bad leaf reply"; return; }
	totNodes += nd; int tgt = t.ty == 'O' ? t.out : t.node; writeR(N[tgt].seq.empty() ? "-" : N[tgt].seq, r, nd, sec, t.sec); addRes(N[tgt].seq, N[tgt].k, r, nd, sec, t.sec, true); Nd& d = N[tgt];
	if (r >= 0){ leavesSolved++; if (d.st < 3 && !(GB && !d.ch && r == 1)){ d.leaf = true; setSt(d, (r == 1) == GB ? 3 : 4); } }
	else { d.tried = max(d.tried, t.sec); d.hint = h[0]; if (d.st == 0 && d.ch){ d.st = 1; d.pn = F(d.p.n); } }
	if (t.ty == 'S' && t.sec > t0of(d.p.n)) logf_("直接解 %s %.0f 秒 → %d(%.1f 秒)", N[tgt].seq.c_str(), t.sec, r, sec);
	recPath(t.path, dt, t.ty == 'S' && N[t.node].st == 2 ? t.node : -1); }
// ---------------- 木の書き出し ----------------
static void wr(FILE* f, int i, bool goal, set<int>& seen){ // goal=true: 状態 3 の証明(目標)、false: 状態 4 の証明(目標の逆)
	if (!seen.insert(i).second) return; Nd& d = N[i]; if (d.term) return; int want = goal ? 3 : 4; if (d.st != want){ logf_("内部エラー: 木に状態 %d の節点 %s", d.st, d.seq.c_str()); return; }
	if (d.leaf){ fprintf(f, "L %s\n", show(d.seq).c_str()); auto r = RES.find(d.k); if (r != RES.end() && !r->second.inRes){ writeR(show(d.seq), r->second.r, r->second.nodes, r->second.sec, r->second.tl); r->second.inRes = true; } return; }
	bool sel = d.ch == goal; // この証明で手を選ぶ側か
	if (d.kid.empty()){ int c = winMove(d.p, seenBlack(d.p)); fprintf(f, "M %s %c\n", show(d.seq).c_str(), HX[c]); return; } // 即勝ち
	if (sel){ for (size_t q = 0; q < d.kid.size(); q++) if (N[d.kid[q]].st == want){ fprintf(f, "M %s %c\n", show(d.seq).c_str(), d.mv[q]); wr(f, d.kid[q], goal, seen); return; } logf_("内部エラー: 手が無い %s", d.seq.c_str()); }
	else { for (int j : d.kid) wr(f, j, goal, seen); if (!goal) for (int j : N[i].out) wr(f, j, goal, seen); } }
static void proofOut(int r, bool goal){ string nm = DIR + (goal ? "/proof.proof" : "/refutation.proof"); FILE* f = wopen(nm + ".tmp", L"wb"); if (!f) return; fprintf(f, "ROOT %s\nGOAL %s\n", show(ROOT).c_str(), (goal == GB) ? "black" : "notblack"); set<int> seen; wr(f, r, goal, seen); fclose(f); MoveFileExW(w16(nm + ".tmp").c_str(), w16(nm).c_str(), MOVEFILE_REPLACE_EXISTING); }
// ---------------- control.txt と status.json ----------------
static int target = 1; static bool stopReq = false; static string ctlErr;
static void readControl(){ FILE* f = wopen(DIR + "/control.txt", L"rb"); if (!f){ target = MAXW; return; } int def = -1, n; bool st = false; vector<array<int,3>> sl; char L[256]; string err; while (fgets(L, sizeof L, f)){ char* h = strchr(L, '#'); if (h) *h = 0; char k[32]; if (sscanf(L, "%31s", k) != 1) continue; int a, b, c, d, v; if (!strcmp(k, "default") && sscanf(L, "%*s %d", &n) == 1) def = n; else if (!strcmp(k, "slot") && sscanf(L, "%*s %d:%d %d:%d %d", &a, &b, &c, &d, &v) == 5) sl.push_back({a * 60 + b, c * 60 + d, v}); else if (!strcmp(k, "stop") && sscanf(L, "%*s %d", &v) == 1) st = v != 0; else err = L; } fclose(f);
	if (def < 0 || !err.empty()){ if (ctlErr != "bad"){ ctlErr = "bad"; logf_("control.txt が不正。前の設定を使う"); } if (st) stopReq = true; return; } ctlErr.clear(); time_t t = time(nullptr); tm* l = localtime(&t); int m = l->tm_hour * 60 + l->tm_min, v = def; for (auto& s : sl) if (s[0] < s[1] ? (s[0] <= m && m < s[1]) : (m >= s[0] || m < s[1])){ v = s[2]; break; } v = max(0, min(v, MAXW)); if (v != target) logf_("目標の本数 %d → %d", target, v); target = v; if (st) stopReq = true; }
static string num(double x){ char b[40]; if (x >= 1e299) return "-1"; snprintf(b, sizeof b, "%.6g", x); return b; }
static void status(int r, const char* state, const char* verdict){ string nm = DIR + "/status.json"; FILE* f = wopen(nm + ".tmp", L"wb"); if (!f) return; int act = 0; string cur; for (auto& w : W) if (w.busy){ act++; if (!cur.empty()) cur += ", "; cur += "\"" + show(w.t.seq) + "\""; }
	fprintf(f, "{\"state\": \"%s\", \"verdict\": \"%s\", \"elapsed\": %.1f, \"workers_active\": %d, \"workers_target\": %d, \"pn\": %s, \"dn\": %s, \"nodes\": %llu, \"leaves_solved\": %llu, \"current\": [%s], \"root\": \"%s\", \"goal\": \"%s\", \"tree_nodes\": %d, \"pid\": %lu, \"updated\": %lld, \"message\": \"%s\"}\n", state, verdict, now(), act, target, num(N[r].pn).c_str(), num(N[r].dn).c_str(), totNodes, leavesSolved, cur.c_str(), show(ROOT).c_str(), GB ? "black" : "notblack", (int)N.size(), GetCurrentProcessId(), (long long)time(nullptr), CONFLICT.c_str()); fclose(f);
	for (int q = 0; q < 5; q++){ if (MoveFileExW(w16(nm + ".tmp").c_str(), w16(nm).c_str(), MOVEFILE_REPLACE_EXISTING)) break; Sleep(20); } }
int main(){
	initLines(); now(); vector<string> a = args_u8(); string goal; const char* use = "usage: c_t_outer.exe --root <seq> --goal black|notblack --run-dir <dir> --sec <s> --max-workers <n> --cand <n> --model core3|plane --weights <path> --leaf y48|zs5 [--tt 22] [--known <res>]... [--t0 10] [--t0deep 15] [--tlong 60] [--tx 5] [--engd 11] [--rtmax 1800] [--leafmin 0]";
	for (size_t i = 1; i < a.size(); i += 2){ if (i + 1 >= a.size()){ fprintf(stderr, "%s\n", use); return 2; } const string &k = a[i], &v = a[i+1]; if (k == "--root") ROOT = v == "-" ? "" : v; else if (k == "--goal") goal = v; else if (k == "--run-dir") DIR = v; else if (k == "--sec") SEC = atof(v.c_str()); else if (k == "--max-workers") MAXW = atoi(v.c_str()); else if (k == "--cand") K = atoi(v.c_str()); else if (k == "--model") MODEL = v; else if (k == "--weights") WEIGHTS = v; else if (k == "--leaf") LEAF = v; else if (k == "--tt") TT = atoi(v.c_str()); else if (k == "--known") KNOWN.push_back(v);
		else if (k == "--t0") T0 = atof(v.c_str()); else if (k == "--t0deep") T0DEEP = atof(v.c_str()); else if (k == "--tlong") TLONG = atof(v.c_str()); else if (k == "--tx") TX = atof(v.c_str()); else if (k == "--engd") ENGD = atoi(v.c_str()); else if (k == "--rtmax") RTMAX = atof(v.c_str()); else if (k == "--leafmin") LEAFMIN = atoi(v.c_str()); else { fprintf(stderr, "unknown option %s\n%s\n", k.c_str(), use); return 2; } }
	for (char& c : ROOT) c = (char)tolower(c); Pos rp = mk(ROOT); if (!rp.ok || (goal != "black" && goal != "notblack") || DIR.empty() || (MODEL != "core3" && MODEL != "plane") || (LEAF != "y48" && LEAF != "zs5") || K < 1 || MAXW < 1 || MAXW > 64 || TT < 10 || TT > 26){ fprintf(stderr, "bad argument\n%s\n", use); return 2; } GB = goal == "black";
	CreateDirectoryW(w16(DIR).c_str(), nullptr); HANDLE lock = CreateFileW(w16(DIR + "/lock").c_str(), GENERIC_WRITE, 0, nullptr, CREATE_ALWAYS, FILE_FLAG_DELETE_ON_CLOSE, nullptr); if (lock == INVALID_HANDLE_VALUE){ fprintf(stderr, "run-dir を開けないか、別の c_t_outer が使用中\n"); return 4; }
	LOGF = wopen(DIR + "/outer.log", L"ab"); logf_("開始 root=%s goal=%s cand=%d model=%s leaf=%s sec=%.0f workers=%d t0=%g/%g tlong=%g tx=%g engd=%d pid=%lu", show(ROOT).c_str(), goal.c_str(), K, MODEL.c_str(), LEAF.c_str(), SEC, MAXW, T0, T0DEEP, TLONG, TX, ENGD, GetCurrentProcessId());
	// X と C は「目標・候補の手数・モデル」が同じときだけ引き継ぐ(R は厳密なのでいつでも使う)
	string rs = DIR + "/results.res", cfg = goal + " " + to_string(K) + " " + MODEL + " " + to_string(ENGD); long xc = 0; { char g[32] = "", m[32] = ""; int k = 0, e = 0; long o = 0; FILE* f = wopen(DIR + "/config.txt", L"rb"); bool same = f && fscanf(f, "%31s %d %31s %d %ld", g, &k, m, &e, &o) == 5 && string(g) + " " + to_string(k) + " " + m + " " + to_string(e) == cfg; if (f) fclose(f); if (same) xc = o; else { FILE* q = wopen(rs, L"rb"); if (q){ fseek(q, 0, SEEK_END); xc = ftell(q); fclose(q); } f = wopen(DIR + "/config.txt", L"wb"); if (f){ fprintf(f, "%s %ld\n", cfg.c_str(), xc); fclose(f); } } }
	loadRes(rs, true, xc); for (auto& k : KNOWN) loadRes(k, false, 0); RESF = wopen(rs, L"ab"); if (!RESF){ fprintf(stderr, "results.res を開けない\n"); return 5; }
	JOB = CreateJobObjectW(nullptr, nullptr); JOBOBJECT_EXTENDED_LIMIT_INFORMATION ji{}; ji.BasicLimitInformation.LimitFlags = JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE; if (!JOB || !SetInformationJobObject(JOB, JobObjectExtendedLimitInformation, &ji, sizeof ji)){ fprintf(stderr, "job object を作れない\n"); return 6; }
	DeleteFileW(w16(DIR + "/proof.proof").c_str()); DeleteFileW(w16(DIR + "/refutation.proof").c_str());
	LIMIT = SEC; int r = getNode(ROOT, 1); if (N[r].st == 5){ /* 根の X は前回の結論 */ } W.resize(MAXW); for (int i = 0; i < MAXW; i++) W[i].id = i; double lastS = -10; bool fatal = false; readControl(); status(r, "running", "");
	while (N[r].st < 3 && now() < LIMIT && !stopReq && !fatal && CONFLICT.empty()){
		if (now() - lastS >= 2){ lastS = now(); readControl(); status(r, "running", ""); if (stopReq) break; }
		int act = 0; for (auto& w : W) if (w.busy) act++; for (int i = MAXW - 1; i >= 0 && act > target; i--) if (W[i].busy){ logf_("本数を減らすので %s を中断", W[i].t.seq.c_str()); killW(W[i]); act--; }
		for (auto& w : W) if (!w.busy && w.proc && target == 0) killW(w);
		bool moved = false;
		for (auto& w : W) if (w.proc){ string L; bool dead; while (readLine(w, L, dead)){ if (!w.ready){ if (L.compare(0, 5, "READY") == 0){ w.ready = true; moved = true; logf_("%s", L.c_str()); if (w.busy) assign(w, w.t); } else { logf_("葉の起動に失敗: %s", L.c_str()); fatal = true; CONFLICT = "leaf start failed"; } } else if (w.busy){ done(w, L); moved = true; } }
			bool hang = w.busy && w.ready && now() - w.t0 > (w.t.ty == 'E' ? 300 : w.t.sec * 1.5 + 60);
			if (dead || hang){ logf_("葉のプロセス pid=%lu が%s(%c %s)", w.pid, hang ? "応答しない" : "落ちた", w.busy ? w.t.ty : '-', w.t.seq.c_str()); bool b = w.busy; Task t = w.t; killW(w); crashes++; if (++crashRun >= 5){ fatal = true; CONFLICT = "leaf keeps crashing"; }
				if (b && hang && t.ty == 'E'){ ENGD = max(3, ENGD - 4); logf_("候補づくりの読みを %d に下げる", ENGD); } else if (b && (hang || crashRun >= 2) && t.ty != 'E'){ int g = t.ty == 'O' ? t.out : t.node; FAILT[N[g].k] = max(FAILT[N[g].k], t.sec); N[g].tried = max(N[g].tried, t.sec); if (N[g].st == 0 && N[g].ch){ N[g].st = 1; N[g].pn = F(N[g].p.n); } recPath(t.path, 0, -1); } moved = true; } }
		for (auto& w : W){ if (w.busy || act >= target || N[r].st >= 3 || fatal) continue; Task t; bool got = false; for (int q = 0; q < 1000000; q++){ again = false; vector<int> path; set<int> seen; t = Task(); got = pick(r, t, path, seen); for (int z = (int)path.size() - 1; z >= 0; z--) recompute(path[z]); if (got || !again || N[r].st >= 3) break; }
			if (!got) break;
			if (t.ty != 'E') t.sec = min(t.sec, max(0.05, LIMIT - now())); if (!w.proc && !spawn(w)){ N[t.node].solving = false; fatal = true; CONFLICT = "cannot start leaf"; break; } act++; moved = true; if (w.ready) assign(w, t); else { w.t = t; w.busy = true; w.t0 = now(); } }
		if (!moved) Sleep(2); }
	bool timeUp = now() >= LIMIT; for (auto& w : W) killW(w); TerminateJobObject(JOB, 1);
	const char* v = N[r].st == 3 ? (GB ? "BLACKWIN" : "NOTBLACK") : N[r].st == 4 ? "EXACT_OTHER" : N[r].st == 5 ? "RESTRICTED_FAIL" : timeUp ? "TIMEOUT" : "STOPPED"; if (N[r].st == 3) proofOut(r, true); if (N[r].st == 4) proofOut(r, false);
	if (!CONFLICT.empty()) v = "STOPPED";
	status(r, N[r].st >= 3 && CONFLICT.empty() ? "done" : "stopped", v); logf_("終了 verdict=%s nodes=%llu leaves=%llu tree=%d crashes=%d %s", v, totNodes, leavesSolved, (int)N.size(), crashes, CONFLICT.c_str());
	printf("root=%s goal=%s verdict=%s time=%.1f leafNodes=%llu leavesSolved=%llu tree=%d %s\n", show(ROOT).c_str(), goal.c_str(), v, now(), totNodes, leavesSolved, (int)N.size(), CONFLICT.c_str()); fflush(stdout); fclose(RESF); fclose(LOGF); CloseHandle(lock); return CONFLICT.empty() ? 0 : 7; }

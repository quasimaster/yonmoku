#pragma once
// ===== 読み深さの段階表(main_plane.cpp / main_core3.cpp / devui/cpp/selfplay.cpp で共通)=====
//
// ai_player_pvs_inc_id2.hpp の YON_DEPTH_TARGET を include 前に差し替える(Web 版と同じ方式)。
// 必ず ai_player_pvs_inc_id2.hpp より前に include すること。
//
//   --depth-stages を指定しないとき(g_depth_stages.n == 0)は、従来の式
//       ((turn)>=29?33:(turn)>=27?15:(level)-1) + g_ply_offset
//   と完全に同一(main_plane.cpp / main_core3.cpp にあった yon_depth_target3 をそのまま移したもの)。
//   指定したときは、表の「開始手数 <= turn」の最後の段階の深さ + g_ply_offset を使う。
//   反復深化の開始深さは d_target と偶奇を合わせる実装(d_start)なので、奇数の深さでも 2 手刻みのまま正しく着地する。
//
// 表の書式: "開始手数:深さ,開始手数:深さ,..." 例 "1:7,27:15,29:33"(自己対戦の従来の設定 = level 8 のとき)
//   段階は 1〜8 個。最初の段階は 1 手目から。開始手数は狭義に増加(1〜64)。深さは 0〜33。
// この関数を呼ぶのは 1 手ごとのルートの 1 回だけなので、段階の数は探索の速度に影響しない。
#include <string>
#include <cstdlib>

struct DepthStages
{
	static const int MAX = 8;
	int n = 0;              // 0 = 従来の式を使う
	int from[MAX] = {};     // 段階の開始手数(turn)
	int depth[MAX] = {};    // その段階の深さ d(読み手数 = d + 1)
};

static DepthStages g_depth_stages;
static int g_ply_offset = 0;

// "1:7,27:15,29:33" を読む。不正なら false と理由。
static bool parse_depth_stages(const char* s, DepthStages& out, std::string* err)
{
	DepthStages r;
	const char* p = s;
	while(*p)
	{
		if(r.n >= DepthStages::MAX) { if(err) *err = "段階は 8 個まで"; return false; }
		char* e = nullptr;
		const long a = strtol(p, &e, 10);
		if(e == p || *e != ':') { if(err) *err = "書式は 開始手数:深さ,... (例 1:7,27:15,29:33)"; return false; }
		p = e + 1;
		const long d = strtol(p, &e, 10);
		if(e == p || (*e != ',' && *e != '\0')) { if(err) *err = "書式は 開始手数:深さ,... (例 1:7,27:15,29:33)"; return false; }
		p = (*e == ',') ? e + 1 : e;
		if(r.n == 0 && a != 1) { if(err) *err = "最初の段階は 1 手目から"; return false; }
		if(r.n > 0 && a <= r.from[r.n - 1]) { if(err) *err = "開始手数は増える順に"; return false; }
		if(a < 1 || a > 64) { if(err) *err = "開始手数は 1〜64"; return false; }
		if(d < 0 || d > 33) { if(err) *err = "深さは 0〜33"; return false; }
		r.from[r.n] = (int)a;
		r.depth[r.n] = (int)d;
		r.n++;
	}
	if(r.n == 0) { if(err) *err = "段階が空です"; return false; }
	out = r;
	return true;
}

// 表を文字列に戻す(表示・記録用)。n == 0 なら "builtin"。
static std::string depth_stages_str(const DepthStages& s)
{
	if(s.n == 0) return "builtin";
	std::string r;
	for(int k = 0; k < s.n; k++)
	{
		if(k) r += ",";
		r += std::to_string(s.from[k]) + ":" + std::to_string(s.depth[k]);
	}
	return r;
}

inline int yon_depth_target3(int turn, int level)
{
	int d;
	if(g_depth_stages.n == 0)
	{
		// const int d = ((turn)>=35?27:(turn)>=27?11:(turn)>=19?9:(level)-1) + g_ply_offset;
		d = ((turn)>=29?33:(turn)>=27?15:(level)-1);
	}
	else
	{
		d = g_depth_stages.depth[0];
		for(int k = 1; k < g_depth_stages.n; k++) if(turn >= g_depth_stages.from[k]) d = g_depth_stages.depth[k];
	}
	d += g_ply_offset;
	return d < 0 ? 0 : d;
}
#define YON_DEPTH_TARGET(turn, level) yon_depth_target3((turn), (level))

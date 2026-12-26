#pragma once
// ===== 高速版モデル(weights/fast/*.fast)の読み込み =====
// 設計: docs/設計書/高速化/implementation-plan-forward-prune.md
//
// 高速版 = 元のモデルの重み(plane / core / alpha)+ 枝刈りの設定(forward_prune.hpp)。重みは複製せず、場所と sha256 だけを書く。
// devui/cpp/make_fast.cpp が作る。形式(# 以降は注釈。1 行 1 項目、順番は自由、sigma・top・solver 以外は 1 回ずつ必須):
//   yonmoku-fast 1                          先頭の行。形式の版
//   name ver0.3-fast                        対局画面などに出す名前
//   base plane/ver0_3.bin                   元の重み(weights フォルダ = このファイルの 2 つ上からの相対パス)。.bin は plane、ほかは core / alpha
//   base_sha256 <64 桁>                     元の重みの照合値。違えば読み込みを止める
//   stages 1:9,19:11,27:13,35:15,39:27      教師データ作成で勧める読みの深さの段階表(UI と速さの計測が使う)
//   depth_plus 2                            読み手数が決められた対局(レーティング計測)で、何手深く読むか(負なら浅く)
//   lmr 3 4 2 / order 3 / cut 4 2.0         forward_prune.hpp の設定(浅読み / 並べ替え / 打ち切り)。使わないものは off
//   top 3 6                                 同じく手の絞り込み(level 3 以上で先頭の 6 手だけ読む)。行が無ければ使わない
//   solver v3 29                            この手番から後ろは、勝ち・引き分け・負けを読み切りの探索器(solver/)で決める。行が無ければ使わない。上限も書ける(solver/setting.hpp)
//   sigma <区分> <level> <平均> <標準偏差>   区分 0〜4 × level 1〜cut_level の全部が必要
// 入出力は cstdio で書く(MinGW ではヘッダの inline 関数内の ifstream が -O1 以上で落ちるため)。
#include "forward_prune.hpp"
#include "evaluate_plane.hpp"   // PlaneWeights / EvalWeightsCore2
#include "endgame_table.hpp"   // egtable::sha256_hex
#include "solver/setting.hpp"
#include <cstdio>
#include <cstring>
#include <string>
#include <vector>

struct FastModel
{
	std::string name, base, base_sha256, stages;
	int depth_plus = 0;
	ForwardPrune prune;
	SolverSetting solver;   // 読み切りの探索器の設定

	static bool read_file(const std::string& path, std::vector<unsigned char>& out)
	{
		FILE* fp = fopen(path.c_str(), "rb");
		if(!fp) return false;
		unsigned char buf[65536];
		size_t n;
		out.clear();
		while((n = fread(buf, 1, sizeof(buf), fp)) > 0) out.insert(out.end(), buf, buf + n);
		const bool ok = !ferror(fp);
		fclose(fp);
		return ok;
	}
	static bool is_fast_file(const std::string& path)
	{
		FILE* fp = fopen(path.c_str(), "rb");
		if(!fp) return false;
		char m[13] = {};
		const bool r = fread(m, 1, 12, fp) == 12 && memcmp(m, "yonmoku-fast", 12) == 0;
		fclose(fp);
		return r;
	}
	// 元のモデルが plane か(そうでなければ core / alpha で、評価関数は EvalFnCore3)
	bool is_plane() const { return base.size() > 4 && base.compare(base.size() - 4, 4, ".bin") == 0; }
	// 設定を 1 行にしたもの(対局の記録のヘッダに残す)
	std::string settings_str() const
	{
		const int OFF = ForwardPrune::OFF;
		char b[4][48] = {"lmr=off", "order=off", "cut=off", ""};
		if(prune.lmr_level != OFF) snprintf(b[0], 48, "lmr=%d/%d/%d", prune.lmr_level, prune.lmr_moves, prune.lmr_reduce);
		if(prune.order_level != OFF) snprintf(b[1], 48, "order=%d", prune.order_level);
		if(prune.cut_level) snprintf(b[2], 48, "cut=%d/%.2f", prune.cut_level, prune.cut_t);
		if(prune.top_level != OFF) snprintf(b[3], 48, " top=%d/%d", prune.top_level, prune.top_moves);
		return std::string(b[0]) + " " + b[1] + " " + b[2] + b[3] + " plus=" + std::to_string(depth_plus)
			+ (solver.from ? " solver=v3/" + std::to_string(solver.from) + "/" + std::to_string(solver.limit) : "");
	}

	// 設定だけを読む(元の重みは読まない)
	bool parse(const std::string& path, std::string* err)
	{
		std::vector<unsigned char> data;
		if(!read_file(path, data)) { *err = "ファイルが開けません: " + path; return false; }
		const std::string all(data.begin(), data.end());
		bool seen[8] = {}, sig[ForwardPrune::BUCKETS][ForwardPrune::MAX_CUT + 1] = {};
		static const char* const KEY[8] = {"yonmoku-fast", "name", "base", "base_sha256", "stages", "depth_plus", "lmr", "order"};
		bool cut_seen = false, top_seen = false, solver_seen = false;
		size_t p = 0;
		int no = 0;
		while(p < all.size())
		{
			size_t q = all.find('\n', p);
			if(q == std::string::npos) q = all.size();
			std::string line = all.substr(p, q - p);
			p = q + 1;
			no++;
			const size_t h = line.find('#');
			if(h != std::string::npos) line.resize(h);
			while(!line.empty() && (line.back() == '\r' || line.back() == ' ' || line.back() == '\t')) line.pop_back();
			if(line.empty()) continue;
			const size_t sp = line.find(' ');
			const std::string k = line.substr(0, sp), v = sp == std::string::npos ? "" : line.substr(sp + 1);
			const auto bad = [&](const char* why) { *err = path + " の " + std::to_string(no) + " 行目: " + why + ": " + line; return false; };
			if(v.empty()) return bad("値がありません");
			char extra;
			if(k == "sigma")
			{
				int b, L;
				double m, s;
				if(sscanf(v.c_str(), "%d %d %lf %lf %c", &b, &L, &m, &s, &extra) != 4 || b < 0 || b >= ForwardPrune::BUCKETS
				   || L < 1 || L > ForwardPrune::MAX_CUT || !(s > 0) || s > 1e5 || !(std::fabs(m) < 1e5)) return bad("値が正しくありません");
				if(sig[b][L]) return bad("同じ項目が 2 回あります");
				sig[b][L] = true;
				prune.mean[b][L] = m;
				prune.sd[b][L] = s;
				continue;
			}
			if(k == "cut")
			{
				if(cut_seen) return bad("同じ項目が 2 回あります");
				cut_seen = true;
				if(v == "off") { prune.cut_level = 0; continue; }
				if(sscanf(v.c_str(), "%d %lf %c", &prune.cut_level, &prune.cut_t, &extra) != 2 || prune.cut_level < 1
				   || prune.cut_level > ForwardPrune::MAX_CUT || !(prune.cut_t > 0) || prune.cut_t > 10) return bad("値が正しくありません");
				continue;
			}
			if(k == "top")
			{
				if(top_seen) return bad("同じ項目が 2 回あります");
				top_seen = true;
				if(v == "off") continue;
				if(sscanf(v.c_str(), "%d %d %c", &prune.top_level, &prune.top_moves, &extra) != 2 || prune.top_level < 1
				   || prune.top_level >= ForwardPrune::OFF || prune.top_moves < 1) return bad("値が正しくありません");
				continue;
			}
			if(k == "solver")
			{
				if(solver_seen) return bad("同じ項目が 2 回あります");
				solver_seen = true;
				if(v == "off") continue;
				if((sscanf(v.c_str(), "v3 %d %c", &solver.from, &extra) != 1 && sscanf(v.c_str(), "v3 %d %llu %c", &solver.from, &solver.limit, &extra) != 2)
				   || solver.from < 20 || solver.from > 60 || solver.limit < 1000 || solver.limit > 1000000000ull) return bad("値が正しくありません(v3、使い始める手番 20〜60、上限の局面の数)");
				continue;
			}
			int i = 0;
			while(i < 8 && k != KEY[i]) i++;
			if(i == 8) return bad("知らない項目です");
			if(seen[i]) return bad("同じ項目が 2 回あります");
			if(no != 1 && i == 0) return bad("先頭の行ではありません");
			seen[i] = true;
			if(i == 0) { if(v != "1") return bad("この版の形式は読めません"); }
			else if(i == 1) { if(v.size() > 40) return bad("名前が長すぎます"); name = v; }
			else if(i == 2) { if(v.find("..") != std::string::npos || v[0] == '/' || v[0] == '\\' || v.find(':') != std::string::npos) return bad("weights フォルダの中の相対パスにしてください"); base = v; }
			else if(i == 3) { if(v.size() != 64) return bad("照合値が正しくありません"); base_sha256 = v; }
			else if(i == 4) stages = v;
			else if(i == 5) { if(sscanf(v.c_str(), "%d %c", &depth_plus, &extra) != 1 || depth_plus < -4 || depth_plus > 8 || depth_plus % 2) return bad("-4〜8 の偶数にしてください"); }
			else if(i == 6)
			{
				if(v == "off") { prune.lmr_level = ForwardPrune::OFF; continue; }
				if(sscanf(v.c_str(), "%d %d %d %c", &prune.lmr_level, &prune.lmr_moves, &prune.lmr_reduce, &extra) != 3 || prune.lmr_level < 1 || prune.lmr_level >= ForwardPrune::OFF
				   || prune.lmr_moves < 1 || prune.lmr_reduce < 2 || prune.lmr_reduce % 2 || prune.lmr_reduce > prune.lmr_level - 1)
					return bad("値が正しくありません(浅くする手数は偶数で、level - 1 以下)");
			}
			else if(v == "off") prune.order_level = ForwardPrune::OFF;
			else if(sscanf(v.c_str(), "%d %c", &prune.order_level, &extra) != 1 || prune.order_level < 1 || prune.order_level >= ForwardPrune::OFF) return bad("値が正しくありません");
		}
		for(int i = 0; i < 8; i++) if(!seen[i]) { *err = path + ": " + KEY[i] + " の行がありません"; return false; }
		if(!cut_seen) { *err = path + ": cut の行がありません"; return false; }
		for(int b = 0; b < ForwardPrune::BUCKETS; b++) for(int L = 1; L <= prune.cut_level; L++)
			if(!sig[b][L]) { *err = path + ": sigma " + std::to_string(b) + " " + std::to_string(L) + " の行がありません"; return false; }
		prune.prepare();
		return true;
	}

	// 設定と、元の重みを読む。元のモデルが plane なら pw、core / alpha なら cw に入る(is_plane() で見分ける)。重みの中身が作ったときと違えば false
	bool load(const std::string& path, PlaneWeights& pw, EvalWeightsCore2& cw, std::string* err)
	{
		if(!parse(path, err)) return false;
#if !USE_SOLVER   // ai_player_pvs_inc_id2.hpp の設定。使えないビルドで、solver の行を黙って無視しない
		if(solver.from) { *err = path + ": このプログラムは、読み切りの探索器(solver の行)を使うモデルに対応していません"; return false; }
#endif
		std::string dir = path;                                   // .../weights/fast/x.fast → .../weights/
		for(int i = 0; i < 2; i++) { const size_t s = dir.find_last_of("/\\"); dir = s == std::string::npos ? (i ? ".." : ".") : dir.substr(0, s); }
		const std::string bp = dir + "/" + base;
		std::vector<unsigned char> data;
		if(!read_file(bp, data)) { *err = "元の重みファイルが開けません: " + bp; return false; }
		if(egtable::sha256_hex(data) != base_sha256) { *err = "元の重みファイルの中身が、高速版を作ったときと違います: " + bp; return false; }
		return is_plane() ? pw.load(bp, err) : cw.load(bp, err);
	}
};

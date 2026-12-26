#pragma once
// ===== 見込みの薄い手を浅く読む枝刈り(高速版)の設定 =====
// 設計: docs/設計書/高速化/implementation-plan-forward-prune.md
//
// ai_player_pvs_inc_id2.hpp の AIPlayerPVSIncID2<F, true> が使う。第 2 引数の既定値は false で、その場合この設定は一切使わない(従来と同じ)。
// αβ法と違って厳密ではない。勝ち負けが見えていない節点(窓が評価値の範囲にあり、相手の決勝点を防ぐ手番でもない)だけで、次の 4 つを行う。
// どれも 1 つずつ切れる(level の値を OFF に、打ち切りは cut_level を 0 に)。全部切ると、枝刈りなしの探索と同じになる。
//   [並べ替え] level >= order_level : 手を、打った後の静的評価(+ すぐのリーチを作る手の加点)の良い順に並べる
//   [浅読み]   level >= lmr_level  : 先頭の lmr_moves 手より後の手は lmr_reduce 手浅く読む。α を超えたら通常の深さで読み直す
//   [手の絞り込み] level >= top_level : 先頭の top_moves 手だけを読み、残りは読まない(読み直しもしない。既定では使わない)
//   [打ち切り] level <= cut_level  : 静的評価と、level 手読んだ値との差の散らばり(標準偏差)の cut_t 倍を見込んでも窓に届かなければ、読まずに返す
// 勝ち負けの確定値(±(INF - 200000) 以上)は、枝刈りをしていても本物の決着から伝わったものだけなので誤らない。
// 勝敗を読み切る深さの探索(ルートの葉がすべて決着に届くとき)では枝刈りを使わない。
#include <cmath>

struct ForwardPrune
{
	static const int BUCKETS = 5, MAX_CUT = 6;
	static const int HEUR = 100000;        // 絶対値がこれ未満なら評価値、以上なら勝敗の確定値
	static const int OFF = 99;             // lmr_level / order_level / top_level がこの値なら使わない
	static const int THREAT_BONUS = 40000; // すぐのリーチを作る手の加点(評価値 5000 点分)
	int lmr_level = 3, lmr_moves = 4, lmr_reduce = 2;
	int order_level = 3;
	int top_level = OFF, top_moves = 6;
	int cut_level = 4;
	double cut_t = 2.0;
	double mean[BUCKETS][MAX_CUT + 1] = {};   // [手数の区分][level]: (level 手読んだ値 - 静的評価) の平均
	double sd[BUCKETS][MAX_CUT + 1] = {};     // 同じく標準偏差
	int up[BUCKETS][MAX_CUT + 1] = {};        // 静的評価 - up >= beta  なら beta を返す(prepare で作る)
	int dn[BUCKETS][MAX_CUT + 1] = {};        // 静的評価 + dn <= alpha なら alpha を返す

	bool any() const { return lmr_level != OFF || top_level != OFF || order_level != OFF || cut_level > 0; }
	static int bucket(int turn) { return turn <= 14 ? 0 : turn <= 20 ? 1 : turn <= 26 ? 2 : turn <= 32 ? 3 : 4; }

	// mean / sd / cut_t を変えたら呼ぶ
	void prepare()
	{
		for(int b = 0; b < BUCKETS; b++) for(int L = 0; L <= MAX_CUT; L++)
		{
			up[b][L] = (int)std::ceil(cut_t * sd[b][L] - mean[b][L]);
			dn[b][L] = (int)std::ceil(cut_t * sd[b][L] + mean[b][L]);
		}
	}
};

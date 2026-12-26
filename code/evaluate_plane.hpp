#pragma once

#include "evaluate_core3.hpp"       // EvalFnCore3(無変更で流用。turn >= 60 の最終盤専用の評価にだけ使う)
#include "eval_weights_plane.hpp"   // PlaneWeights / plane_feat

// 評価値 = 鉛直 10 面の面パターン表の重みの和(面の評価値だけ。現行の項は使わない)。
// 設計: docs/設計書/評価関数パラメータ/investigation-plane-pattern-features.md §7
//
// - turn < 60 : 10 面の重みの和だけ。既存 29 本・核 6 本は足さない。
//   重み表は 葉局面の手番 で選ぶ(turn 奇数 = 黒番 → 先手用 / turn 偶数 = 白番 → 後手用)。
//   手数による区分は無い。面の種類による区別も無く、10 面すべてが同じ表を使う。
//   値は「葉で次に打つ側(Me)から見た値」なので、negamax の符号反転とそのまま整合する。
// - turn >= 60: 現行の最終盤専用の評価(段パリティ規則。evaluate_alpha_t_w.hpp の reach_layer_intersection_t)。
//   この範囲では現行の評価関数は重みを一切参照せず規則だけで値を決める(他の項は turn >= 60 で 0 を返す)ので、
//   EvalFnCore3 に組み込み既定値の重みを渡して呼ぶ。結果は重みに依存しない。
//
// 面の評価値の計算は plane_feat::term(plane_feature.hpp)。検証ツールと共有する。

struct EvalFnPlane
{
	const PlaneWeights* pw;

	int operator()(const BoardInc2 &board, unsigned long long rMe, unsigned long long rYou, unsigned long long hand) const
	{
		const int turn = board.b.turn();
		const bool sec = (turn & 1) == 0;   // turn 偶数 = 白番の局面 → 後手用
		if (turn >= 60) return EvalFnCore3{&EvalWeightsCore2::builtin(), sec}(board, rMe, rYou, hand);
		return plane_feat::term(board.b.Me, board.b.You, pw->table(sec));
	}

	// 手の並べ替え用の静的評価(b で次に打つ側から見た値)。高速版の探索(forward_prune.hpp)だけが使う
	int order_value(const Board& b) const { return plane_feat::term(b.Me, b.You, pw->table((b.turn() & 1) == 0)); }
};

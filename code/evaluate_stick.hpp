#pragma once

#include "evaluate_plane.hpp"        // EvalFnPlane(turn >= 60 の最終盤専用の評価と、手の並べ替え用の値)
#include "eval_weights_stick.hpp"    // StickWeights

// plane_US_stick の評価関数。評価値 = 面の点数の和(plane と同じ)+ 棒の点数の和 + (NN があれば)NN の点数。
// 重みと計算の説明は eval_weights_stick.hpp。turn >= 60 は plane と同じ最終盤専用の評価。

struct EvalFnStick
{
	const StickWeights* sw;

	int operator()(const BoardInc2& board, unsigned long long rMe, unsigned long long rYou, unsigned long long hand) const
	{
		const int turn = board.b.turn(), v = EvalFnPlane{&sw->plane}(board, rMe, rYou, hand);
		return turn >= 60 ? v : v + sw->term((turn & 1) == 0, turn, board.b, rMe, rYou);
	}
	// 高速版の手の並べ替え用。面の点数だけを使う(順番を決めるだけなので、速さを優先する)
	int order_value(const Board& b) const { return EvalFnPlane{&sw->plane}.order_value(b); }
};

#pragma once

#include "evaluate_core2.hpp"   // EvalFnCore2(無変更で流用)

// ★奇数手読み対応版の評価関数オブジェクト。
// 流用元 EvalFnCore2 との差分は「先手用 / 後手用の重みを、AI の手番ではなく 葉局面の手番 で選ぶ」点だけ。
//   - 評価値はどちらも「葉で次に打つ側(Me)から見た値」なので、negamax の符号反転とそのまま整合する。
//   - 先手用の重みは奇数 turn(黒番)、後手用は偶数 turn(白番)の局面用
//     (bucket_fir = (turn-4)/14 / bucket_sec = (turn-5)/14)なので、局面の偶奇で選ぶのが学習分布どおり。
//   - reach_layer_intersection_t は元から葉の手番 now で fir/sec を選んでいるので、全項の選び方がこれで揃う。
// 奇数手読みでは、例えば先手 AI の葉は白番局面になり、後手用の重みで白から見た値を出す(親で符号反転)。
//
// ■ 偶数手読みでも流用元とは一致しない点に注意
//   evaluate_board は相手リーチを止める強制手のノードでは葉評価をせずに level - 1 で潜る(level が負になりうる)ため、
//   偶数手読みでも葉の約 18 %(実測: level 8・2 局)は AI と逆の手番の局面になる。流用元はそこにも AI 側の重みを
//   使っていたが、本版は局面の手番に合った重みを使う。したがって評価値・指し手・ノード数は流用元と変わる。
//   -DEVAL3_BY_LEAF_TURN=0 で流用元(AI の手番で固定)に戻せる。この場合 --ply-offset 0 なら流用元と完全に同一。
#ifndef EVAL3_BY_LEAF_TURN
#define EVAL3_BY_LEAF_TURN 1
#endif

struct EvalFnCore3
{
	const EvalWeightsCore2* w;
	bool sec_ai;   // この AI が後手か(EVAL3_BY_LEAF_TURN=0 のときだけ使う)

	int operator()(const BoardInc2 &board, unsigned long long rMe, unsigned long long rYou, unsigned long long hand) const
	{
#if EVAL3_BY_LEAF_TURN
		const bool sec = (board.b.turn() & 1) == 0;   // turn 偶数 = 白番(Me が白)→ 後手用エントリ
#else
		const bool sec = sec_ai;                      // 流用元と同じ(AI の手番で固定)
#endif
		return EvalFnCore2{w, sec}(board, rMe, rYou, hand);
	}

	// 手の並べ替え用の静的評価(c で次に打つ側から見た値)。高速版の探索(forward_prune.hpp)だけが使う
	int order_value(const BoardInc2& c) const { return (*this)(c, Board::reach(c.b.Me), Board::reach(c.b.You), c.b.valid_move()); }
};

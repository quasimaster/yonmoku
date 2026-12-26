#pragma once
// =============================================================================
//  solver_move.hpp : 読み切りの探索器(solver.hpp)で、打つ手まで選ぶ
//
//  ai_player_pvs_inc_id2.hpp が、USE_SOLVER = 1 のときだけ読み込む。使うのは、設定に solver の行がある高速版モデルだけ(fast_model.hpp)。
//  AI の決まり: 手(result と best)を決めたときだけ、AI の状態(置換表・killer・history)と乱数を使う。
//  上限を超えて決められなかったときは何も変えないので、続けて行ういままでの読みは、この探索器が無いときと 1 つも違わない。
// =============================================================================
#include "solver.hpp"
#include <algorithm>
#include <utility>

namespace solver
{
// 手番の側が勝ちそうか。直前の手番の値(相手から見た値)、無ければ自分の前の手番の値で見込む。聞く順番に使うだけなので、外れても答えは変わらない
template<class GameT>
bool likely_win(const GameT& game, int turn)
{
	const auto value = [&](int t) { return t < 1 ? INF : t % 2 ? game.evaluatesfir_tmp[(t + 1) / 2] : game.evaluatessec_tmp[t / 2]; };   // INF = 値の無い手番
	if (value(turn - 1) != INF) return value(turn - 1) <= 0;
	return value(turn - 2) == INF || value(turn - 2) >= 0;
}

// 勝ち・引き分け・負け(result)と、打つ手(best。1 つのマスのビット)を決める。上限を超えたら false(呼んだ側は、いままでの読みに進む)。
//   勝ち      : 浅い読みで実際に四目までの勝ちが見つかれば、いちばん早い勝ちの手。無ければ、勝てる手から無作為に 1 つ(1,000 局面以内で勝ちと分かる手が先)
//   引き分け  : 引き分けにできる手から無作為に 1 つ(同じ)
//   負け      : 浅い読みの評価がいちばん良い手(同点なら無作為)
// 勝ち・引き分け・負けと「その手で勝てる(引き分けにできる)」ことは、必ず読み切りの探索器が決める。浅い読みは、手の選び方にだけ使う。
// limit = 勝ち・引き分け・負けを決めるまでに読んでよい局面の数。いままでの読みも読み切りになる手番では、代わりに limit_full(ふつうは LIMIT_FULL)を使う(超えると、もっと時間のかかる読みに戻るため)。
// hand = 打ってよい手(相手の決勝点があれば、防ぐ手だけ)。すぐ勝てる手が無いときに呼ぶ。
static const int SHALLOW = 7;   // 浅い読みの深さ(根の 1 手 + 7)
template<class AI, class BoardI>
bool choose(AI& ai, const Board& board, const BoardI& bi, unsigned long long hand, unsigned long long limit, int& result, unsigned long long& best)
{
	const int turn = board.turn();
	const bool full = EG_TABLE_ON && turn + 1 + YON_DEPTH_TARGET(turn, ai.level) >= 57;   // この手番では、いままでの読みも読み切りになる
	if (full && turn + 1 + SHALLOW >= 57) return false;                                    // 残りが少なければ(49 手目〜)、いままでの読みがすぐに終わるので任せる

	// (1) 勝ち・引き分け・負け
	result = wdl(board, likely_win(*ai.game, turn), full ? limit_full : limit);
	if (result == UNKNOWN) return false;

	// (2) 浅い読み。move() の根の読みと同じ形で、深さ 3・5・7。mx = 値、mv = いちばん良い手の集まり
	int mx = -INF;
	unsigned long long mv = 0;
	if (result != DRAW)
	{
		if constexpr (AI::FORWARD_PRUNE) { ai.prune_now = ai.prune->any(); if (ai.prune_now) ai.tt_pruned = true; }
		std::pair<int, unsigned long long> roots[16];
		int n = 0;
		for (const unsigned long long mask : move_order)
			for (unsigned long long h = hand & mask; h; h &= h - 1) roots[n++] = std::make_pair(0, h & -h);
		for (int d = 3; d <= SHALLOW; d += 2)
		{
			mx = -INF;
			mv = 0;
			for (int i = 0; i < n; i++)
			{
				const auto c = bi.place_fast_clone(roots[i].second);
				int ev;
				if (mx == -INF) ev = -ai.search_root(c, d, -INF, -mx + 1, 0);
				else
				{
					ev = -ai.search_root(c, d, -mx - 1, -mx + 1, 0);
					if (ev >= mx + 1) ev = -ai.search_root(c, d, -INF, -mx, 0);
				}
				roots[i].first = ev;
				if (mx < ev) mv = 0, mx = ev;
				if (mx == ev) mv |= roots[i].second;
			}
			std::stable_sort(roots, roots + n, [](const auto& a, const auto& b) { return a.first > b.first; });
			if (mx >= INF - 200000 || mx <= -(INF - 200000)) break;
		}
	}

	// (3) 打つ手。cand = 試す順に並べた候補
	unsigned long long cand[16];
	int m = 0;
	const auto add_shuffled = [&](unsigned long long set) {
		const int from = m;
		for (unsigned long long h = set; h; h &= h - 1) cand[m++] = h & -h;
		for (int i = m - 1; i > from; i--) std::swap(cand[i], cand[from + AI_RNG() % (i - from + 1)]);
	};
	if (result == LOSE) { add_shuffled(mv); best = cand[0]; return true; }
	const bool line = result == WIN && mx > INF - 100000;   // 四目までの勝ちが見えている(値は INF - 四目になる手番)
	if (line) add_shuffled(mv);
	add_shuffled(line ? hand & ~mv : hand);
	// 勝ち・引き分けは決まっているので、当てはまる手が必ずある。試す順に、1 手 1,000 局面までで聞いて、初めに当てはまった手を打つ。
	// (1) の証拠が表に残っているので、ふつうは 1 周で見つかる。見つからなければ、1 手ごとの上限を 10 倍ずつ広げて聞き直す
	const int own = 1 - turn % 2, side = result == WIN ? own : 1 - own;
	for (unsigned long long step = 1000; ; step *= 10)
	{
		bool unknown = false;
		for (int i = 0; i < m; i++)
		{
			budget = used + step;
			const int w = wins(board.You, board.Me | cand[i], side);
			if (w == (result == WIN)) { best = cand[i]; return true; }   // 勝てる手(引き分けなら、相手が勝てない手)
			if (w == UNKNOWN) unknown = true;
		}
		if (!unknown) return false;   // 答えが食い違ったとき。起こらないはずだが、いままでの読みに任せる
	}
}
} // namespace solver

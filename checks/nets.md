# How many moves without check can a win require?

**At least four on one pair of opening histories.** In each game the
player to move can force mate within 27 plies. For any strategy that
forces a win, the opponent can make that player spend at least four
moves without giving check on some line. This holds even if we let
the winning player take as long as the rules allow.

| Black to move after 6.Ba6 | White to move after 6...Ba3 |
| --- | --- |
| ![Black can capture on g2 without check.](../docs/boards/net-four.svg) | ![White can capture on g7 without check.](../docs/boards/net-four-split.svg) |

On the left, play `1.Nf3 e5 2.e3 Bb4 3.Nxe5 Qf6 4.Nc6 dxc6 5.Qf3 Qxf3 6.Ba6`.
On the right, play `1.e3 Nf6 2.e4 e6 3.Bb5 Nxe4 4.Qf3 Nc3 5.dxc3 Qf6 6.Qxf6 Ba3`.
Both positions have clock one, all four castling rights and no prior
occurrence. None of the boards on this page has an en passant target.

The winning plans start with **6...Qxg2** or **7.Qxg7**. Each capture
resets the clock and leaves 22 legal replies. The attacker can win
quickly after some replies. For example, `7.Bf1 Qxh1 8.Kd1 Qxf1#`
finishes the game on the left. The lower bound concerns the opponent's
most demanding choices. Whether four non-checks suffice is open.

## What changed in the opening proof?

We kept the [opening replies](intercept.md) fixed. Both the Lean
and python-chess replays remove the same **16 pairs** from 939,683
requests, leaving **939,667**. All 16 have wins in both move orders
at the recorded histories. The same table gives a defense against a
loss for any clock and history, where an earlier draw can prevent mate.
The value of the starting position remains open.

We also tried using the new trees to reach more of the remaining
requests. Adding their paths to the earlier [search](rejoin.cpp)
increased the number of usable positions from 135,705 to 174,468.
Neither run found a further return from the 939,667 requests. Other
choices of replies could give a different result.

The 16 plans have mate deadlines between 15 and 31 plies, counting
the first move. Each deadline is an upper bound. The table groups
the pairs by the lower bound we checked separately for the number of
moves without check. Each pair appears once.

| Required moves without check on some line | Pairs | Defensive replies per order | Returns to an ancestor per order |
| ---: | ---: | ---: | ---: |
| At least 1 | 5 | 2,627 | 29 |
| At least 2 | 1 | 903 | 3 |
| At least 3 | 9 | 172,284 | 958 |
| At least 4 | 1 | 356,430 | 1,356 |

## Why a repeated position helps

The [kernel example](Nets.lean) gives a win within 21 plies in each
of the next two games. Even without a deadline, no winning strategy
can give check on every turn.

| After 1.c4 e5 2.Qb3 Nc6 3.Qd3 Bb4 4.c5 Qh4 5.Qa6 Bxc5 6.Qxb7 | After 1.e3 c5 2.e4 Qb6 3.Nc3 Qd6 4.Bb5 c4 5.Qh5 Qa3 6.Bxc4 Qxb2 |
| --- | --- |
| ![Black to move at clock zero.](../docs/boards/net-queen.svg) | ![White to move at clock zero.](../docs/boards/net-queen-split.svg) |

Both positions are first occurrences with all castling rights.
The queen takes a pawn with check, then takes a bishop with check.

| After 6...Qxf2+ 7.Kd1 Qxf1+ 8.Kc2 | After 7.Qxf7+ Kd8 8.Qxf8+ Kc7 |
| --- | --- |
| ![Black can check with the knight on d4.](../docs/boards/net-check.svg) | ![White can check with the knight on d5.](../docs/boards/net-check-split.svg) |

The clock is one. Only Black retains castling rights on the left
(`kq`), only White on the right (`KQ`). These are first occurrences.
The winning plan uses the knight now. After `8...Nd4+ 9.Kd3`,
Black can play **9...Bxb7**, taking the queen without check.
On the right the corresponding line is `9.Nd5+ Kd6 10.Bxb2`.

What if the player keeps checking with the queen instead? One
defensive choice brings the game back to the same position.

| After 8...Qf5+ 9.Kd1 Qf1+ 10.Kc2 | After 9.Qf4+ Kd8 10.Qf8+ Kc7 |
| --- | --- |
| ![Second occurrence with Black to move.](../docs/boards/net-return.svg) | ![Second occurrence with White to move.](../docs/boards/net-return-split.svg) |

The placement, turn and castling rights match the preceding row.
The clock is now **five**. Each current position has occurred twice,
and each arrow would reach a position seen once before. The second
occurrence alone does not settle the game.

The [checker](../SolveChess/Reflect/AllowanceLoop.lean) verifies
one legal answer to every attack within the remaining allowance.
A branch can end when no such attack exists or when it reaches an
ancestor with the same repetition key. An ancestor had at least as
much allowance left. Its answers therefore still work. Induction on
the number of turns to survive justifies reusing the answers for
any finite deadline. The game's decreasing measure bounds the length
of every legal line, so the obstruction applies to any forced win.

## Reproduce the checks

Run `KERNEL_JOBS=2 bash checks/nets.sh python3` with
`chess==1.11.2`. Stockfish helped find candidates. Replay requires
only the [hints](nets.txt) and the repository's checkers.

* [Reconstruction](guided.cpp) expands the hints to 26,038 paths.
  [Compiled Lean](../RankedReplay.lean) rebuilds the trees, checks
  every plan and its clock conditions, and tests both players from
  a shared table of 55,755 scored keys. The separate defense check
  covers 55,771 keys including the 16 starting positions.
* [The Python replay](guided.py) checks the legal escapes, draw
  claims and mates in both histories. The script exports a Lean module
  per pair. CI kernel-checks the first two pairs, their shared players
  and the second pair's cyclic defense. The larger concrete results
  use compiled Lean and independent python-chess replays.
* [The defensive search](allowance.cpp) limits how far it searches
  for a return. The [Lean checker](../AllowanceReplay.lean) and
  [Python replay](nets.py) reject branches that end only because
  the search ran out of depth.

For the full membership check, run `bash checks/nets.sh python3 .lake/intercept/final.tsv`
after the full [interception replay](intercept.sh). It compares the
exported plans with the isolated run and checks the sorted remainder
in `.lake/nets/full/remaining.tsv`. Add `.lake/compel/full/pool.txt`
as the last argument to repeat the search for further returns.

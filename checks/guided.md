# Reusing mating ideas across opening positions

**47 more requests have a forced win in both opening orders.** The
[previous search](bridges.md) left 959,683 requests. Keeping every
opening choice fixed, this step leaves **959,636**. One request
covers two actual histories, with Black defending in the direct
line and White defending in the other. We count it once.

We used Stockfish 18 to suggest promising continuations and searched
for complete mating trees. Forty starts supplied hints. Seven more
could use hints from another start. The [input](guided.txt) records
248 move sequences. Rebuilding the trees yields 9,368 paths to mate
and 26,135 distinct position keys in the direct orientation.
Reproduction needs no engine or evaluation scores.

## What survives a change of position?

| Black to play after 5.Kd4 | White to play after 5...Kd5 |
| --- | --- |
| ![White's queen is on e1. Black can play d5.](../docs/boards/guide-queen.svg) | ![Black's queen is on e8. White can play d4.](../docs/boards/guide-queen-split.svg) |

On the left, 1.e3 e5 2.Ke2 Bb4 3.Qe1 Qh4 4.Kd3 e4+ 5.Kd4
leaves the white king exposed. **5...d5** gives White 25 legal
replies. One of the 96 branches is 6.Bb5+ c6 7.Nf3 Qf6+ 8.Ne5 Ne7
9.g4 cxb5 10.Qd1 Qb6#.

On the right, 1.e3 e6 2.e4 Ke7 3.Bb5 Qe8 4.Qh5 Kd6 5.e5+ Kd5
allows **6.d4**. The corresponding line is 6...Bb4+ 7.c3 Nf6
8.Qf3+ Ne4 9.Ne2 g5 10.cxb4 Qd8 11.Qb3#.

| Black to play after 5.Kd4 | White to play after 5...Kd5 |
| --- | --- |
| ![White has played f3 and the queen is still on d1.](../docs/boards/guide-pawn.svg) | ![Black has played f6 and the queen is still on d8.](../docs/boards/guide-pawn-split.svg) |

Replace 3.Qe1 with **3.f3** on the left and 3...Qe8 with **3...f6**
on the right. For all four boards the clock is one, the current
position has occurred once and there is no en passant target.
Castling rights are `kq` on the left and `KQ` on the right.

The same pawn push still works. The knight can no longer move to
the square occupied by the f-pawn. White has 24 replies to 5...d5
and the new tree has 50 branches. One runs 6.Bb5+ c6 7.Bxc6+ Nxc6+
8.Kxd5 Be6#. On the right the line is 6.d4 Bb4+ 7.c3 Bxc3+
8.Nxc3+ Kxd4 9.Be3#. Rechecking all the replies gives a seven-ply
deadline here, down from eleven for the first pair.

## What Lean verifies

The [search](guided.cpp) reads a `start` with a turn limit, clock and
opening moves. Each `play` supplies a prefix of a proposed plan.
An `also` record reuses those prefixes at a new starting history.
At every step the search enumerates the actual opponent moves. An
inapplicable opponent move in a borrowed plan can disappear. Every
new move needs an answer. For omitted branches the [search for
checks](mating.hpp) must force mate within the remaining turns.

The [exporter](guided.py) reconstructs both histories and creates one
Lean module per pair. The [shared strategy](../SolveChess/Reflect/Threats.lean)
keeps the strongest score at each key. Its [first move](../SolveChess/Reflect/Advance.lean)
counts toward the deadline, including when it resets the clock.
The following are upper bounds in half-moves, or plies.

| Plies through mate | 7 | 11 | 13 | 15 | 17 | 19 | 21 | 23 | 25 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Pairs | 1 | 6 | 11 | 6 | 8 | 5 | 4 | 2 | 4 |

The deadlines apply at the actual opening histories. At other clocks
or repetition histories a draw claim could interrupt the attack.
[Threats.defendAttacks](../SolveChess/Reflect/Guided.lean) turns
the same scores into a non-losing player for each color at **every**
clock and history. The [collection tests](Guided.lean) check the
winning and defensive players and prove that the direct requests
can all be answered at clock zero.

[Threats.reduce](../SolveChess/Reflect/Guided.lean) lets an answer
for the remaining table cover the earlier table if each original
entry is retained or matches a certified root by position key.
The compiled Lean checker and [independent audit](reuse_audit.py)
check the full list and the count. The kernel checks the individual
proofs and the general implication. It does not evaluate a proof of
membership for the entire 959,683-row file.

## A remaining line that permits promotion

| Black to play after 5.hxg7 | White to play after 5...hxg2 |
| --- | --- |
| ![White's g7 pawn threatens the rook on h8.](../docs/boards/unavoidable-promotion.svg) | ![Black's g2 pawn threatens the rook on h1.](../docs/boards/unavoidable-promotion-split.svg) |

The left board follows 1.Nc3 e5 2.h4 Bb4 3.h5 Qg5 4.h6 Qd8 5.hxg7.
The right board follows 1.e3 Nc6 2.e4 h5 3.Bb5 h4 4.Qg4 h3
5.Qd1 hxg2. Both have clock zero, full castling rights (`KQkq`)
and no en passant target. No position has repeated in either history.

**All 30 legal moves on either board allow the opposing pawn to take
the corner rook and promote.** White can play gxh8=Q on the left
while keeping the queen on d1. Black can play gxh1=Q on the right
while keeping the queen on d8. All three underpromotions are also
legal in every case. The [move tests](Promotion.lean) find only one
defense on each board that allows an immediate recapture of the
new queen. It is 5...Qf6 on the left and 6.Qf3 on the right.

[PromotionPair](../SolveChess/Reflect/PromotionPair.lean) proves
this with the actual draw rules. A short cooperative path to mate
after each reply shows that play is still live. No player has to
follow that path. [Required.fromOpening](../SolveChess/Reflect/Promotion.lean)
shows that any initial strategy choosing the listed defensive moves
must preserve its guarantee after **each** promotion allowed by its
next choice. A strategy can choose a different opening. We have no
proof that the extra queen wins, so this request stays on the list.

## Reproduce

The first two commands check the promotion results. The third rebuilds
all the trees, tests damaged input and kernel-checks two pairs.
The fourth checks all 47 proof modules and assembles the full players.
The last compares the generated modules against a full replay from
the [preceding stage](bridges.md#reproduce) and checks the remaining
requests, their digest and the promotion example.

```sh
lake build SolveChess.Reflect.PromotionPair --wfail
lake env lean -DwarningAsError=true checks/Promotion.lean
uv run --with chess==1.11.2 bash checks/guided.sh python
KERNEL_JOBS=2 uv run --with chess==1.11.2 bash checks/guided.sh python
uv run --with chess==1.11.2 bash checks/guided.sh python .lake/bridges/full/remaining.tsv
```

The manual workflow publishes `.lake/guided/full/remaining.tsv` as
`guided-requests`. Each row retains its half-move clock and opening.

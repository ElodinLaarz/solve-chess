# Can the book avoid the forced promotion?

**Yes. Two knight captures remove the only request where the opponent
could promote on the next turn against every legal reply.** The new
book still needs 939,683 full-game defenses, one per pair. Preventing
an immediate promotion does not tell us the value of any of them.

| Experiment | Prior pairs | Pairs removed | Pairs added | Still open |
| --- | ---: | ---: | ---: | ---: |
| [Keep the opening fixed](compel.md) and share continuations | 939,943 | 579 | 280 | 939,644 |
| Change two branches to intercept the pawn | 939,644 | 7 | 46 | **939,683** |

The first step gives a conditional defense for every removed request.
The second changes the opening and avoids seven requests. Their values
remain open. The extra 39 pairs buy us a way around one known tactical
problem. We do not know which book is easier to defend.

## Two ways to allow the same promotion

| Black to play after 5.hxg7 or 7.hxg7 | White to play after 5...hxg2 or 7...hxg2 |
| --- | --- |
| ![White can promote by capturing the rook on h8.](../docs/boards/unavoidable-promotion.svg) | ![Black can promote by capturing the rook on h1.](../docs/boards/unavoidable-promotion-split.svg) |

The [earlier proof](guided.md#a-remaining-line-that-permits-promotion)
covers all 30 legal replies. Whatever the defender chooses, the pawn
can take the corner rook, promote to a queen and keep its original queen.
Two different sequences of moves in the book reach this same threat.

| Route | Black defending | White defending |
| --- | --- | --- |
| Early | 1.Nc3 e5 2.h4 Bb4 3.h5 Qg5 4.h6 Qd8 5.hxg7 | 1.e3 Nc6 2.e4 h5 3.Bb5 h4 4.Qg4 h3 5.Qd1 hxg2 |
| Late | 1.Nc3 e5 2.Nd5 Nc6 3.h4 Bb4 4.h5 Nf6 5.h6 Ng8 6.Nc3 Nb8 7.hxg7 | 1.e3 Nc6 2.e4 Nd4 3.Nc3 h5 4.Bb5 h4 5.Nf3 h3 6.Ng1 Nc6 7.Nb1 hxg2 |

In each column the late arrival takes four extra plies. Each final
position is a first occurrence. A knight returned to its earlier
square, but the pawn moves changed the board. All diagrams on this
page show clock zero, castling rights `KQkq` and no en passant target.

## The early capture

Replace 4...Qd8 with **4...Nxh6** on the left or 5.Qd1 with
**5.Nxh3** on the right.

| White to play after 4...Nxh6 | Black to play after 5.Nxh3 |
| --- | --- |
| ![The knight on h6 took the advancing pawn.](../docs/boards/intercept-early.svg) | ![The knight on h3 took the advancing pawn.](../docs/boards/intercept-early-split.svg) |

The queen stays on the g-file. Of the 24 legal replies, both advances
of the f-pawn open a diagonal to the king.

| Black to play after 5.f3 | White to play after 5...f6 |
| --- | --- |
| ![The queen can mate on g3.](../docs/boards/intercept-mate.svg) | ![The queen can mate on g6.](../docs/boards/intercept-mate-split.svg) |

**5...Qg3#** and **6.Qg6#** also work after the double pushes 5.f4
and 5...f5. In those alternatives the pawn is one square farther
forward. No opposing pawn can capture en passant. The [kernel
proof](Intercept.lean) checks each mate in the actual history.
That leaves 22 pairs to defend here.

## The late capture

Replace 6...Nb8 with **6...Nxh6** on the left or 7.Nb1 with
**7.Nxh3** on the right.

| White to play after 6...Nxh6 | Black to play after 7.Nxh3 |
| --- | --- |
| ![Black's other knight remains on c6.](../docs/boards/intercept-late.svg) | ![White's other knight remains on c3.](../docs/boards/intercept-late-split.svg) |

Here the queen is still on its home square. None of the 24 legal
replies permits mate in one. All 24 pairs appear on the new list.

The [general theorem](../SolveChess/Reflect/InterceptPlay.lean)
characterizes both captures. A strategy that makes the chosen
capture and guarantees at least a draw exists in **both** games
if and only if, for **each** opposing reply, a full-game defense
exists in at least one of the two orders. The choice can differ
between replies. The proof checks that both games are still live,
that no draw claim is lost in switching histories and that each
reply reaches the matching key and clock. The reference strategy
can choose the capture first and restart its defense after the
opponent's move.

## What the large replays check

* **Original opening.** Start from the 939,943 requests. Look at
  candidate replies for which just one escape still needs an answer.
  Group those escapes by position key. A new target might cover
  several starts at once. We selected [280 candidate targets](intercept_targets.tsv)
  using material, short tactical searches and Stockfish for move
  selection. The evaluations have no role in the proof. The search
  recomputes the clock requirements with all the targets present.
  Compiled Lean checks 40,122 replies against 392,700 attacks,
  including transfers to 230,244 retained providers. Every escape
  from a cycle still needs an answer. [Reuse.afterReduction](../SolveChess/Reflect/Rejoin.lean)
  lets the original book use this reduction and still choose either
  order independently for each final pair.
* **Revised opening.** The [search](rejoin.cpp) takes the original
  requests, 48 possible continuations after the captures, and the
  280 candidates. We withhold the old promotion request. A single
  replay from all 20 first moves checks 687,590 replies against
  5,716,762 attacks. Of the 588 unused inputs, 579 were covered
  conditionally in the first experiment, seven were avoided, and
  two allow the mates above. The [independent replay](reuse_audit.py)
  checks the moves and compares the remaining list.
* **Promotion test.** For each remaining pair, [compiled Lean](../FreshPairs.lean)
  checks both histories, the clocks, the absence of repeated keys,
  and the existence of a legal reply after which no legal move
  promotes. [Reflection](../SolveChess/Reflect/Intercept.lean) gives
  the same result in the other order. [Python](intercept.py) separately
  checks both orders wherever an opposing pawn could be on its
  penultimate rank. This is a one-turn test at the remaining requests.
  A full-game defense might allow a promotion by choice or later on.

## Which targets still matter?

We withheld 958 providers one at a time. They comprise 632 earlier
shared targets, the 280 new ones and the 46 new replies to the knight
captures. The [same target](compel.md) still affects 13 of the 20
first moves. Four of the new targets could be withheld together
without losing coverage in this search. All four remain on the
verified list. Testing dependence on a pool of moves does not check
an alternative book.

## Reproduce

Run `bash checks/intercept.sh python` with Lean and `chess==1.11.2`.
It checks the kernel results, all 328 candidate pairs and the rejection
of the previous promotion threat. For both full experiments, run
`bash checks/intercept.sh python .lake/compel/full` after the full
[previous step](compel.md#reproduce) in the manual workflow.

To replay the two plans without running the search, put `remaining.tsv`
from `expanded-requests` and the contents of `intercepted-requests` in
`book`. Run the following from the repository root.

```sh
lake build reuse freshPairs --wfail
python checks/intercept.py book
cat book/remaining.tsv checks/intercept_targets.tsv > book/joined.tsv
cat book/remaining.tsv book/extra.tsv > book/list.tsv
.lake/build/bin/reuse book/joined.tsv book/sparse.plan book/fixed-check.tsv
.lake/build/bin/reuse --opening book/list.tsv book/book.plan book/final-check.tsv
cmp book/fixed.tsv book/fixed-check.tsv
cmp book/final.tsv book/final-check.tsv
python checks/reuse_audit.py book/joined.tsv book/sparse.plan book/fixed.tsv
python checks/reuse_audit.py --opening book/list.tsv book/book.plan book/final.tsv
.lake/build/bin/freshPairs --intercept book/final.tsv
python checks/intercept.py book book/remaining.tsv
```

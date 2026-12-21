# When does a mating plan survive a different history?

**We proved 31 more wins in both opening orders, leaving 937,277
requests for a full-game defense.** We held the [previous opening](third.md)
fixed. No reply changed and no removed request depends on another
open request. The longest checked plan guarantees mate within 35 plies,
including the first move. The deadlines are upper bounds.

The [13 checks](third.md#can-the-deeper-replies-return-to-the-book)
at eleven of the deeper requests have 16 legal responses between
them. Three responses allow mate in one. Each check still has at
least one response we have yet to cover. The 31 wins came from
other requests, one at the fifth attack and 30 at the sixth.

## The first move matters

A player defending against an opening win needs only a non-loss.
The [verified defenses](../SolveChess/Reflect/Guided.lean) can supply
that at any clock and history. To reuse the stronger **win** at a
different arrival, we must account for draw claims.

| First move | Pairs | What survives a change of history? |
| --- | ---: | --- |
| Capture | 25 | The win and its deadline |
| Pawn move without capture | 1 | The win and its deadline |
| Check without a reset | 5 | The non-loss. From clock 98 this first move cannot force a win |

[EntryClock.both](../SolveChess/Reflect/EntryClock.lean) proves the
two tests for both orders. A reset leaves only the new key relevant
to repetition. The same positional player can then meet the original
deadline on every reachable, ongoing visit to the starting key.
See [the history proof](../HISTORY.md#how-much-of-a-reachable-history-can-matter).

For each of the five other checks the opponent has a legal reply that
also leaves the clock running. Starting at 98, the check brings it to
99. The opponent can declare that reply to claim a draw at 100. At
higher clocks the game could already end automatically in a draw.
This rules out a win **with that first move**. Another move may win.
The test gives no general transfer guarantee below 98 either.

## One capture keeps its deadline

The first row of each table shows the original arrival. The second
shows the same position key after a [98-ply tour by the queens](arrivals.txt).
On return, the current key has occurred twice. Every other key in the
history has occurred once. The player to move has no draw claim at
either arrival. The indicated moves all reach new keys.

Black plays `Qxf2+` after
`1.c4 e5 2.Qb3 Nc6 3.Qd3 Bb4 4.c5 Qh4 5.Qa6 Bxc5 6.Qxa7`.
In the other order White plays `Qxf7+` after
`1.e3 c5 2.e4 Qb6 3.Nc3 Qd6 4.Bb5 c4 5.Qh5 Qa3 6.Bxc4 Qxa2`.
Both captures reset the clock to zero and force mate within 17 plies.

| Arrival | Black to move, KQkq, no en passant | White to move, KQkq, no en passant |
| --- | --- | --- |
| Clock 0, seen once | ![Black can capture on f2](../docs/boards/branch-reset-0.svg) | ![White can capture on f7](../docs/boards/branch-reset-0-split.svg) |
| Clock 98, seen twice | ![Black can still capture on f2](../docs/boards/branch-reset-98.svg) | ![White can still capture on f7](../docs/boards/branch-reset-98-split.svg) |

## A check allows a claim

Black plays `Qe1+` after
`1.c4 e5 2.Qa4 Nc6 3.Kd1 Qh4 4.b4 Bxb4 5.Nh3 Bxd2 6.f4`.
In the other order White plays `Qe8+` after
`1.e3 c5 2.e4 Qa5 3.Nc3 Kd8 4.Qh5 b5 5.Bxb5 Nh6 6.Bxd7 f5`.

| Arrival | Black to move, kq | White to move, KQ |
| --- | --- | --- |
| Clock 0, seen once | ![Black can check on e1, raw target f3](../docs/boards/branch-claim-0.svg) | ![White can check on e8, raw target f6](../docs/boards/branch-claim-0-split.svg) |
| Clock 98, seen twice | ![Black's check allows a claim, no target](../docs/boards/branch-claim-98.svg) | ![White's check allows a claim, no target](../docs/boards/branch-claim-98-split.svg) |

The initial en passant targets f3 and f6 expire during the tours.
Neither target permits a legal capture, so the repetition keys agree
within each column. At clock zero the checks force mate within 27
plies. At 98 the opponent can declare the only escape, `Kc2` or
`Kc7`, and claim a draw. Neither escape has occurred before.

## How to check the plans

Stockfish suggested candidate moves. We keep the [instructions](branches.txt)
needed to reconstruct the trees. Running the checks needs no engine.

1. [Expand](branches.py) 1,803 numbered rows and 31 starts into 6,300
   move sequences. A row names a move, a default continuation and
   exceptions indexed by the opponent's reply. References point to
   earlier rows. Zero asks the [search](guided.cpp) to finish that
   branch with checks. Every legal response still needs a continuation.
2. [Compiled Lean](../RankedReplay.lean) rebuilds the trees from 124,182
   paths in the direct order, checks the wins in both orders, and
   classifies the first moves. The shared table has 173,894 keys.
   [Separate checks](Arrivals.lean) replay the four longer histories.
   A cooperative path to mate establishes that play is still possible.
3. The [kernel test](Branches.lean) checks the smallest tree, with 168
   paths, and its deadline on all reachable ongoing arrivals in both
   orders. The other concrete trees use compiled replay. The general
   theorems are kernel checked.
4. [Lean](../Reuse.lean) and an [independent python-chess audit](reuse_audit.py)
   check the closed defense across 173,925 keys including the starts,
   and verify which requests leave the list. The script also rejects
   a cycle in the instructions and a plan with one missing leaf.

With Lean, a C++20 compiler and Python with `chess==1.11.2`, run
the first command for the 31 starts. To repeat the reduction, first
[generate the full input](third.md#reproduce-the-results), then run
the second command.

```sh
bash checks/branches.sh python3
bash checks/branches.sh python3 .lake/advance/full0/remaining.tsv
```

## Can another request enter these defenses?

The [search](inside.cpp) checks each outstanding key, all legal replies,
and every opposing response to a candidate reply. At the last step
at least one response must reach a verified key and the rest must
reach either verified keys or outstanding requests with sufficient
clock. A return to an outstanding request would still be conditional.

Across 937,277 requests and 32,472,329 legal replies we found no
matches. We repeated the scan with the independent defenses from six
earlier collections. The combined 323 starts cover 260,967 distinct
keys and give the same result. We also tried matching on piece
placement and turn alone, keeping the lowest required clock when
several keys collapsed. Even that gave no candidates. These are
search results in the direct order. They leave longer paths open.
Only checked continuations in both orders can remove requests.

## What can one player reuse across all seven collections?

[Filter the independent defenses](collect_wins.py) to those where
every submitted path ends in mate. This leaves 172 trees. The other
151 include paths ending without mate and retain their original
non-loss guarantees. Compiled Lean checked all 172 trees together
and played the starts with one shared table of 254,557 ranked keys
in both opening orders. The 31 wins above are included in the 172.

The prescribed first move resets the clock in 116 pairs. In 54,
the opponent can claim from clock 98. Two more have a first move
that leaves the clock running but gives the opponent no way to
keep it running. One is immediate mate. In the other every legal
reply resets the clock.

[Lean proves](../SolveChess/Reflect/ForcedReset.lean) an exact test
for that last situation. Consider the position **after** the first move,
with the opponent to move. If every legal reply resets the clock,
the same positional player keeps its original deadline on any other
reachable arrival at that position unless the opponent can claim
immediately. In that case no strategy wins. Checkmate takes precedence
over a claim. The proof compares both the clock and the repetition
count, then transfers the continuation separately after each reply.

After running the sample checks for the six earlier collections, use
these commands to reproduce the searches and the joint replay. The
search skips grants and conditional returns when building its index.
Only the second search ignores castling and en passant rights.

```sh
d=.lake/branches
set -- "$d/roots.tsv" "$d/plan" \
    .lake/advance/sample/next.tsv .lake/advance/sample/tree.txt \
    .lake/nets/sample/roots.tsv .lake/nets/sample/paths.txt \
    .lake/guided/roots.tsv .lake/guided/sample/paths.txt \
    checks/long_roots.tsv .lake/bridges/sample/paths.txt \
    checks/threat_roots.tsv .lake/threats/sample/paths.txt \
    checks/reuse_roots.tsv .lake/reuse/sample/plan.txt
"$d/inside" "$d/full/remaining.tsv" "$@"
"$d/inside" --placement "$d/full/remaining.tsv" "$@"
python3 checks/collect_wins.py "$d/joint" "$@"
.lake/build/bin/rankedReplay --entry-clocks "$d/joint/timed.tsv" "$d/joint/plan"
```

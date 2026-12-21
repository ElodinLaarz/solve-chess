# Can a player keep checking to secure a draw?

**No, on either of these two opening lines.** Any strategy that
guarantees at least a draw must allow the opponent to force it to
play **three moves without check within 11 plies**. Captures and
promotions count if they do not give check. We still have to find
a strategy that can secure a draw, or show that none exists.

| Black to move, clock two | White to move, clock two |
| --- | --- |
| ![Black can start with a queen check or push the d-pawn.](../docs/boards/rejoin-target.svg) | ![White has the reflected choices.](../docs/boards/rejoin-target-split.svg) |

On the left, play 1.a3 e5 2.c3 Nc6 3.e4 Qh4 4.g4 Qd8 5.a4 Nb8
6.f4 Qh4+ 7.Ke2. On the right, play 1.e3 a6 2.e4 c6 3.Nc3 e5
4.Qh5 g5 5.Qd1 a5 6.Nb1 f5 7.Qh5+ Ke7. The queen returned to its
earlier square after several pawns moved. Both positions are first
occurrences. All four diagrams on this page have no en passant
target. Only Black retains castling rights on the left (`kq`),
only White on the right (`KQ`).

This [pair](compel.tsv) was the most costly to withhold in the
[previous search](rejoin.md#which-shared-defense-should-we-try-first).
Even with the extra replies below, removing it from the candidate
defenses leaves only seven of the 20 first moves covered. Other
choices of replies could change that result.

## Why the player has to stop giving check

| Moves without check the opponent can force | By the player's turn | Plies | Replies checked per order | Live endpoints per order |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 3 | 5 | 7 | 5 |
| 2 | 4 | 7 | 360 | 285 |
| 3 | 6 | 11 | 12,227 | 10,833 |

Each row uses a separate tree of replies. For any strategy that
guarantees at least a draw, **some** legal continuation permitted
by that strategy spends the indicated number of non-checks by the
deadline. Other lines can spend fewer. The deadlines may admit
improvements.

For example, follow one branch of the last tree.

| Black's first two moves do not give check | White's first two moves do not give check |
| --- | --- |
| 7...d5 8.Nf3 Qxg4 9.Qe1 Qxf3+ 10.Kxf3 Bg4+ 11.Kxg4 Nf6+ 12.Kh3 | 8.d4 Nf6 9.Qxg5 Qe8 10.Qxf6+ Kxf6 11.Bg5+ Kxg5 12.Nf3+ Kh6 |
| ![Black to move, clock two, with no check available.](../docs/boards/compel-end.svg) | ![White to move, clock two, with no check available.](../docs/boards/compel-end-split.svg) |

The pawn push and the queen's first capture used two non-checks.
Three checks followed. Now **all 30 legal moves** in each diagram
spend a third non-check. Both positions are first occurrences.
The last capture reset the clock, and the final knight check and
king move brought it back to two.

Could the game already be over? One possible continuation on the
left is 12...Nxe4 13.Kh4 h5 14.Bh3 Be7#. Its counterpart on the
right is 13.Nxe5 Kh5 14.h4 Bh6 15.Be2#. The players cooperate in
these lines. They prove that the positions are live. They say
nothing about whether either player can force mate.

## What Lean checks

The [general proof](../SolveChess/Reflect/Compel.lean) follows
the actual history. At each turn it rules out a draw claim now
or after a proposed move using distinct position keys and a
halfmove clock below 99. For every legal choice still within the
budget the tree supplies a legal reply. At each leaf every legal
move exceeds the budget, and a path to mate proves that the game
can continue. Working backwards establishes that no earlier
position on the way to the leaf was dead.

The kernel verifies the general implication and the
[seven-reply tree](Rejoin.lean) in both orders, including both
opening histories. The [compiled Lean checker](../CompelReplay.lean)
and [python-chess audit](compel.py) replay all three rows. The
[search](compel.cpp) can reuse a suggestion from another history.
The checkers must still validate it everywhere it occurs.

## Can we avoid this pair by changing replies?

We still need this pair in the revised book. We did avoid **138
other pairs**, bringing the list from 940,081 to **939,943**. Of
the 656 shared targets, 639 remain. The other 121 omissions were
outside that group. No omitted pair gets a full-game defense from
this experiment.

The [search](rejoin.cpp) tries new replies at the previous requests.
It keeps a candidate if at most one opposing move still lacks an
answer, since one new reply can fill a gap in another. That adds
107,911 candidates. We recompute the minimum clocks, test each
shared target in turn and withhold the 17 individually avoidable
targets together. The final replay allows **zero** unanswered
attacks outside the remaining requests.

Starting from all 20 first moves, compiled Lean and python-chess
check 685,285 replies against 5,714,634 attacks. The remaining
pairs retain the exact histories and clocks checked in the
[earlier book](rejoin.md). The same conditional theorem applies.
To obtain a draw from this book we would still need a full-game
defense in at least one order for every remaining pair.

## Reproduce

With C++20, the repository's Lean toolchain and a Python interpreter
with `chess==1.11.2`, run the following from the repository root.

```sh
bash checks/rejoin.sh python
bash checks/compel.sh python
```

This checks all three trees and [two more shared requests](shared.md),
rejects a truncated path to mate and
a missing non-check, and expands a small book covering every first
move. After the full rejoin step of the [manual workflow](../.github/workflows/lean.yml),
run `bash checks/compel.sh python .lake/rejoin/full` for the full
search and replay.

To check just the final book, put `one.tsv` from the
`rejoined-requests` artifact and the contents of `expanded-requests`
in a directory named `book`.

```sh
lake build reuse freshPairs --wfail
.lake/build/bin/reuse --opening book/one.tsv book/book.plan book/replayed.tsv
python checks/reuse_audit.py --opening book/one.tsv book/book.plan book/replayed.tsv
.lake/build/bin/freshPairs book/replayed.tsv
cmp book/remaining.tsv book/replayed.tsv
```

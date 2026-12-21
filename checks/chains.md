# Can checks bring play back into the book?

**Yes. We reduced 65 requests to other requests already on the list.**
The [previous stage](scripts.md) left 937,240 pairs. Holding all opening
moves fixed leaves **937,175**. The new continuations depend on
308,565 retained requests. None of the 65 is counted as an independent
win. Proving a non-loss at every remaining pair, in either move order
per pair, would settle the opening as a draw.

## A choice between mate and a return

| Black defending, castling kq | White defending, castling KQ |
| --- | --- |
| ![Black to move at clock two, Qf4+ indicated](../docs/boards/chain-start.svg) | ![White to move at clock two, Qf5+ indicated](../docs/boards/chain-start-split.svg) |
| 1.c4 e5 2.c5 Bxc5 3.Nf3 Bxf2+ 4.Kxf2 Qf6 5.a3 Nc6 6.Kg3 | 1.e3 c5 2.e4 c4 3.Bxc4 Nf6 4.Bxf7+ Kxf7 5.Qf3 a6 6.Nc3 Kg6 |

Both positions occur for the first time at clock two with no en
passant target. In the left column Black plays **6...Qf4+**. In the
right column White plays **7.Qf5+**. Both checks allow just two
king moves. Castling rights stay the same throughout each column.

**Going to the h-file loses.** A pawn push uncovers a check and
the only reply is a double pawn move.

| Black to move after 7.Kh3 d5+ 8.g4 | White to move after 7...Kh6 8.d4+ g5 |
| --- | --- |
| ![Black mates with Qxg4](../docs/boards/chain-mate.svg) | ![White mates with Qxg5](../docs/boards/chain-mate-split.svg) |

These are first occurrences at clock zero. The raw en passant targets
are g3 and g6. Neither capture is legal. **8...Qxg4#** and **9.Qxg5#**
finish the game.

**Returning to the f-file repeats an earlier position.** The defender
puts the queen back. The opponent now has 22 legal moves again.

| White to move after 7.Kf2 Qf6 | Black to move after 7...Kf7 8.Qf3 |
| --- | --- |
| ![White may repeat Kg3 at clock five](../docs/boards/chain-again.svg) | ![Black may repeat Kg6 at clock five](../docs/boards/chain-again-split.svg) |

Each position first occurred at clock one, just after the knight
developed. This second visit has clock five and no en passant target.
Playing the indicated move would reach the first pair of diagrams
for the second time, now at clock six. No threefold claim is available
yet. We can reuse the queen check. Every other move must still be
covered, even if the king continues around the same loop many times.

The [kernel proof](Chains.lean) reduces the first request to the 21
other attacks at the earlier clock. The [small replay](chain_sample.tsv)
matches those attacks against actual retained requests in both opening
orders. It checks 25 attacks in total. Removing the final queen capture
leaves one attack unanswered, and both verifiers reject the plan.

## Where the 65 returns came from

A check can leave several escapes. A mating tree can deal with one,
another check can force a return on a second, and a third can reach
a retained request directly. We searched for these combinations by
following checks, stopping a branch when it reached a known response,
a repeated position or mate. We also tried moves without check at
the start and after an escape with no recorded answer.

We kept [113 candidate paths](chains.txt). To rebuild the plan we
give the [search](rejoin.cpp) those paths, the [earlier pool](third.md)
and the mating paths from [advance](advance.md), [branches](branches.md)
and [scripts](scripts.md). The paths propose moves. All legal opposing
moves must pass the replay, including ones missing from the paths.

To see which paths helped, we reran the search on the same 937,240
requests with progressively larger sets of candidate moves. Every
row retained all the returns found in the preceding row.

| Available paths in addition to the request histories | Candidate returns |
| --- | ---: |
| The 113 new paths | 28 |
| Add the earlier pool | 58 |
| Add the 26 mating plans from the twelve deeper replies | 58 |
| Add the next 31 mating plans | 59 |
| Add the most recent 37 mating plans | 65 |

The smaller runs measure the search. Only the last row supplies the
full reduction we replayed. A different move pool could yield more
returns.

* Of the 65 first replies, 62 give check and three do not. The
  [compiled Lean replay](../Reuse.lean) and an [independent
  python-chess replay](reuse_audit.py) check 115,676 replies and
  583,783 attacks from 75,357 distinct attacking positions.
* The replay tracks the earliest needed clock and checks the rights
  at the actual arrival. Lean checks 269 distinct transfers that
  require simulating a reply chosen without an en passant option.
* Every removed request has a local answer. Every outside dependency
  points to a retained request. [Reuse.reduce](../SolveChess/Reflect/Reuse.lean)
  proves the reduction under these checks. The kernel example above
  covers one return. The full computation uses compiled code.

## Can one check help on several boards?

The 65 returns include two of the 285 remaining [advanced kings](scripts.md#do-these-scripts-work-on-new-boards).
Of the other 283, the same 114 pairs still fit at least one partial
script. A script sees only the opponent's moves since entry. At each
missing instruction, we tried a check legal on every board that needs
that instruction. We require immediate mate somewhere and at most
one reply everywhere else. We prefer the move that mates on the most
boards and break ties by coordinate notation.

Each addition resolves at least one branch without increasing the
number of unresolved branches elsewhere. We repeated the search
until no further check passed this test. Both scripts improved in
two rounds. The [independent player](chains.py) replays both orders
and checks that their missing branches agree.

| Starting script | Partial matches | Missing branches before | After round one | After round two |
| --- | ---: | ---: | ---: | ---: |
| First five | 109 | 7,143 | 5,818 | 5,726 |
| Next four | 89 | 8,197 | 6,034 | 5,778 |

These are counts of unanswered branches across boards, with a branch
counted once per starting pair within each script. The two groups
overlap. None of the 114 has a complete defense from this experiment.

## Three pairs now have just one escape

The second script adds the same mating move on three of the seven
pairs that began with two missing instructions. On the left, follow
`1.e4 e5 2.Ke2 Nc6`, the indicated pawn move, then `3...Bb4 4.Kf3`,
the knight check on d4 and `5.Kg4 d5+`. On the right, start with
`1.e3 e5 2.e4 Ke7 3.Nc3`, the reflected pawn move, then `4.Bb5 Kf6`,
the knight check on d5 and `5...Kg5 6.d4+`. The knight captures
the pawn in the first row only.

| Earlier pawn move | White to move, kq, target d6 | Black to move, KQ, target d3 |
| --- | --- | --- |
| 3.d4 or 3...d5 | ![White can escape to g3 after losing the d-pawn](../docs/boards/chain-taken.svg) | ![Black can escape to g6 after losing the d-pawn](../docs/boards/chain-taken-split.svg) |
| 3.d3 or 3...d6 | ![White can escape to g3 with the pawn on d3](../docs/boards/chain-short.svg) | ![Black can escape to g6 with the pawn on d6](../docs/boards/chain-short-split.svg) |
| 3.h4 or 3...h5 | ![White can escape to g3 with the pawn on h4](../docs/boards/chain-wing.svg) | ![Black can escape to g6 with the pawn on h5](../docs/boards/chain-wing-split.svg) |

All six are first visits at clock zero. The double pawn push reset
the clock from one in the first row and four in the other rows.
There is no legal en passant capture. The indicated destinations
are also fresh and have clock one.

* On the left **6.Kh5 g6#** leaves **6.Kg3** as the only escape.
* On the right **6...Kh4 7.g3#** leaves **6...Kg6** as the only escape.

[Lean checks the six histories](OneEscape.lean). For each pair, the
[general theorem](../SolveChess/Reflect/OneEscape.lean) shows that a
strategy committed to the checking pawn move can guarantee at least a
draw exactly when the escape can be defended in either order. This
holds on every reachable, ongoing visit to the starting key, even
when the clock or history differs. Committing to the pawn push gives
up any available draw claim at entry. Another first move could have
a different value. All three escapes still need defenses.

## How long can the defense keep checking?

After the indicated king move, every strategy that guarantees at
least a draw must permit a line where the defender plays **two
moves without check** by the following deadlines. We count plies
from the escape. The result applies separately to both recorded
histories in each row.

| Earlier pawn move | Deadline | Replies checked per order | Live endpoints per order |
| --- | ---: | ---: | ---: |
| 3.d4 or 3...d5 | 13 plies | 1,355 | 1,265 |
| 3.d3 or 3...d6 | 13 plies | 2,559 | 1,796 |
| 3.h4 or 3...h5 | 7 plies | 509 | 469 |

The [search](compel.cpp) allows one move without check and finds an
opposing reply to every move within that allowance. The
[Lean checker](../CompelReplay.lean) and [independent replay](compel.py)
verify the trees and the cooperative paths to mate showing that the
endpoints are live. This rules out a defense relying entirely on
checks. A single move without check is also insufficient. These
finite tests give no game value.

The [next experiment](follow_up.md) tests the same queen move
after each escape and proves exactly what would justify both moves.

## Reproduce the checks

Use Lean, a C++20 compiler and Python with `chess==1.11.2`. The first
command runs the kernel examples, the 22-row sample, the rejection
test and the three searches for required moves without check.
For the second, first [generate the larger list](scripts.md#reproduce-the-results)
and retain the pool from [the three-turn test](third.md#reproduce-the-results).

```sh
bash checks/chains.sh python3
bash checks/chains.sh python3 .lake/third/pool.txt
```

The [full check](chains.sh) writes the retained requests to
`.lake/chains/full/remaining.tsv`, checks their digest and repeats the
experiment on the 283 advanced kings. The three escapes are still on
the list through their original requests.

To repeat the comparison above after the full check, start with
the new paths. Then take successively longer prefixes of the
generated pool. Each mating path adds one line.

```sh
d=.lake/chains
book=.lake/scripts/full/remaining.tsv
"$d/search" "$book" checks/chains.txt > "$d/only.plan"
n=$(wc -l < .lake/third/pool.txt)
n=$((n + $(wc -l < checks/chains.txt)))
for paths in /dev/null .lake/advance/full0/tree.txt .lake/branches/plan .lake/scripts/plan; do
    n=$((n + $(awk '$1 == "line" {k++} END {print k+0}' "$paths")))
    head -n "$n" "$d/pool" > "$d/prefix"
    "$d/search" "$book" "$d/prefix" > "$d/prefix.plan"
done
```

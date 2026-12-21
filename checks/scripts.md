# Can one script win on different boards?

**Two scripts cover nine pairs of positions.** Each script plays a
fixed first move. From then on it chooses moves using only the sequence
of opposing moves since entry. A different starting board can give the
opponent an extra escape. The script has to handle that escape wherever
it is legal.

Together with 28 individual plans, these give **37 more forced mates**
in both opening orders. We kept every reply in the [previous opening
book](branches.md) fixed. The number of requests fell from 937,277 to
**937,240**. Each removed request has a full defense independent of
the remaining book. These counts measure work left in this book.
The result of chess from the initial position remains open.

## Two routes to the same attack

Each row shows a direct opening on the left and its partner on the
right. The first row spends a turn moving the a-pawn. In the second
row the king takes a longer route. That leaves the a-pawn at home and
the halfmove clock three plies higher.

| Route | Black to move, castling kq | White to move, castling KQ |
| --- | --- | --- |
| Straight, clock 0 | ![Black to move with White's pawn on a3](../docs/boards/script-straight.svg) | ![White to move with Black's pawn on a6](../docs/boards/script-straight-split.svg) |
| Detour, clock 3 | ![Black to move with White's pawn on a2](../docs/boards/script-via-c4.svg) | ![White to move with Black's pawn on a7](../docs/boards/script-via-c4-split.svg) |

All four positions occur for the first time and have no en passant
target. The proposed pawn move also reaches a fresh key in every case.

| Route | Direct order | Split order |
| --- | --- | --- |
| Straight | `1.e3 e5 2.Ke2 Bb4 3.a3 Bf8 4.Kd3 e4+ 5.Kd4 Qh4 6.c3` | `1.e3 e6 2.e4 Ke7 3.Bb5 a6 4.Bf1 Kd6 5.e5+ Kd5 6.Qh5 c6` |
| Detour | `1.e3 e5 2.Ke2 Bb4 3.c3 Bf8 4.Kd3 e4+ 5.Kc4 Qh4 6.Kd4` | `1.e3 e6 2.e4 Ke7 3.Bb5 c6 4.Bf1 Kd6 5.e5+ Kc5 6.Qh5 Kd5` |

After **6...d5**, White has 29 legal moves on the first board and
30 on the second. If White plays **7.Qe1**, Black plays **7...Nc6+**.
White's only reply is **8.Kxd5**, allowing **8...Be6#**. The same
instructions reflected across the ranks give **7.d4 Qe8 8.Nc3+ Kxd4
9.Be3#** in the split order. [The kernel test](Scripts.lean) checks
the three plies starting with the knight check on all four histories.
The full replay also covers every alternative to the queen move.

## What can the scripts share?

We grouped candidate trees by their first move. At each decision,
we tried a move legal on every board still in play. For each legal
opposing move we kept just the boards where that reply was possible,
then repeated the search. A board leaves the search once play ends in
mate. Stockfish helped find candidates. No engine is needed for replay.

| Pairs | Entry clocks in file order | Decisions counted separately | Distinct sequences of opposing moves | Mate within |
| --- | --- | ---: | ---: | ---: |
| First five | 0, 3, 0, 1, 0 | 1,555 | 970 | 15 plies |
| Next four | 1, 0, 1, 9 | 1,095 | 1,011 | 19 plies |

The empty sequence counts as one decision per script. Both groups
start with the same pawn push, but the recorded answers disagree
after a common reply. Forcing all nine plans into one script fails
in both the Lean and Python tests.

**Exactly 30 scripts reproduce these 37 plans.** The two groups and
28 singletons give the upper bound. Take the first member of each
group and all 28 singletons. For each of the 435 pairs of representatives,
[the independent check](scripts.py) finds a common sequence of opponent
moves where the prescribed answers differ. One deterministic script
can cover at most one representative. This argument fixes the recorded
choices. Other winning moves might allow fewer scripts.

## What Lean checks

[Script.sound](../SolveChess/Reflect/Script.lean) turns a successful
check into a playable strategy with a mate deadline. The strategy
knows the history length at entry. It reads the opponent's move from
consecutive position keys. The checker requires that decoding to match
the actual move on every legal branch. It checks automatic endings
and the opponent's draw claims, including claims by declaring a move.

`Script.together` applies the same script to each group member and
its reflection to the other opening order. It preserves each member's
own deadline. The first move resets the clock in all nine cases, so
`Script.reuse` transfers those deadlines to any reachable, ongoing
arrival at the same repetition key.

Across all 37 pairs, 22 first moves reset the clock. In the other 15,
starting at clock 98 would let the opponent declare a reply reaching
100 after the prescribed move. That limits reuse of those particular
moves. We checked each win at its actual entry clock. The deadlines
range from 7 to 29 plies and need not be optimal.

## Reproduce the results

With Lean, a C++20 compiler and Python with `chess==1.11.2`, run the
first command to check the 37 starts. For the second, first [generate
the full input](branches.md#how-to-check-the-plans).

```sh
bash checks/scripts.sh python3
bash checks/scripts.sh python3 .lake/branches/full/remaining.tsv
```

1. [Expand](branches.py) the [numbered instructions](scripts.txt)
   and [reconstruct](guided.cpp) 38,983 paths to mate.
2. [Compiled Lean](../RankedReplay.lean) checks every tree in both
   orders. The option `--scripts 5,4` groups consecutive starts and
   checks each leftover plan separately. The general theorems and the
   four-history example above are kernel checked. The 37 complete
   trees use compiled replay.
3. [Python](scripts.py) plays both shared scripts against every legal
   reply in both orders. [Lean](../Reuse.lean) and a [separate
   audit](reuse_audit.py) check the defenses across 63,162 keys
   including the 37 starts. The full run also checks the remaining
   requests against a fixed digest.

## Do these scripts work on new boards?

Of the 37 wins, 18 come after White's fifth move and 19 after the
sixth in the direct order. White's king stood on at least the fourth
rank in 321 of the original requests. We closed 36 of these. The
full run [tests both scripts](scripts.py) against the other 285,
keeping the recorded prescriptions fixed. **Neither script covers
any of the 285 unchanged.**

For each sequence of opposing moves, stop at the first missing
instruction and keep checking the other branches. Reject the script
for that board if any existing instruction fails, for example by
prescribing an illegal move. Check both orders and require the same
set of missing instructions whenever the script survives.

| Script | Only missing instructions | Exactly two missing |
| --- | ---: | ---: |
| First five | 109 | 7 |
| Next four | 89 | 6 |
| Distinct pairs across both | 114 | 7 |

No pair lacks just one instruction. Each missing instruction could
require a whole new subtree or turn out to have no winning move.
All 285 pairs remain open.

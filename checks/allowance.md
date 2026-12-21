# When must a winning player stop checking?

Five more requests from the [previous list](converge.md) have forced
mates within 17 plies in both opening orders. This leaves **958,857**
requests. The five wins do not overlap the 673 shared targets. The
opening replies are unchanged.

For one pair we know exactly what the attacker can guarantee by
including a single move without check. Count the attacker's non-checks
on each line, including captures that give no check. The other side
can make any legal reply. A ply is one move by either side.

| Non-checks allowed per line | Result for both opening orders | Verification |
| ---: | --- | --- |
| 0 | No winning strategy, even with unlimited time | Lean kernel |
| 1 | Mate in at most 17 plies, impossible within 16 | Lean kernel |
| 2 | The defender can prevent mate through 16 plies | Compiled Lean checker and Python replay |
| 3 | Mate in at most 15 plies | Lean kernel |

The two-non-check result still needs a kernel proof. We have no lower
bound here on the fastest win with unrestricted moves.

## A pawn push buys time for the attack

| Black to play after `1.e3 e5 2.Qe2 Bb4 3.f4 Qh4+ 4.Kd1 e4 5.d3 exd3 6.Na3` | White to play after `1.e3 e6 2.e4 Qe7 3.Bb5 f5 4.Qh5+ Kd8 5.e5 d6 6.exd6 Na6` |
| --- | --- |
| ![Black can take the queen on e2 with check](../docs/boards/allowance-start.svg) | ![White can take the queen on e7 with check](../docs/boards/allowance-start-split.svg) |

The halfmove clock is one. Only Black has castling rights on the
left, only White on the right. Each side with rights retains both.
Every diagram here shows the first occurrence of its position in
that history, with no en passant target.

| After `6...dxe2+ 7.Kxe2 Qe1+ 8.Kd3` | After `7.dxe7+ Kxe7 8.Qe8+ Kd6` |
| --- | --- |
| ![Black can push the d-pawn two squares](../docs/boards/allowance-push.svg) | ![White can push the d-pawn two squares](../docs/boards/allowance-push-split.svg) |

Both plans now spend a non-check on **8...d5** or **9.d4**. The
pawn opens the diagonal for the bishop on c8 or c1. The clock
drops from two to zero. In the slower plan, one long line continues
`9.c3 Qd1+ 10.Bd2 Bf5+ 11.Kd4 Nc6+ 12.Kxd5 Nf6+ 13.Kc4 Be6+ 14.Kd3 Rd8#`.
The queen and bishop give check in that order.

The faster plan can bring the bishop out first and spend two more
non-checks on captures.

| After `8...d5 9.c3 Bf5+ 10.Kd4` | After `9.d4 c6 10.Bf4+ Kd5` |
| --- | --- |
| ![Black can capture the bishop without check on f1](../docs/boards/allowance-choice.svg) | ![White can capture the bishop without check on f8](../docs/boards/allowance-choice-split.svg) |

The clock is two. One long line finishes
`10...Qxf1 11.Ne2 Qxe2 12.Nb1 Qd3+ 13.Ke5 Qe4#`. Both queen
captures use the extra allowance. The strategies cover all replies,
including deviations before the pawn push. The proof does not say
that the push itself is forced.

## How the checks work

The [fast hints](allowance_fast.txt) reconstruct 119 mating lines
for the first pair. The [other hints](allowance_once.txt) reconstruct
213 lines for all five pairs together. The first pair occurs in both
files and counts once. The [shared players](Guided.lean) also guarantee
at least a draw at every clock and history. The promises of mate
use the actual opening histories, where the clock and repetitions
permit the wins.

A winning player can move between different branches of a table.
Counting non-checks along the original branches alone would miss
such switches. [Marked](../SolveChess/Reflect/Marked.lean) uses
the fact that the player's score increases on every ply. Mark each
score that can follow a non-check. Each marked score can occur at
most once on a line. For the first pair, the slower strategy needs
one mark and the faster one needs three.

For the converse, the [search](allowance.cpp) supplies one reply
to every legal attack within the remaining allowance. The
[checker](../SolveChess/Reflect/Allowance.lean) regenerates those
attacks. After each reply it charges the attacker for the previous
move if necessary. An attack ending in mate would have no reply.
A draw on the way also contradicts a forced win.

* With checks alone, a tree of 61 replies exhausts the legal checks.
  The [proof](Allowance.lean) verifies it for 10,000 attacking turns.
  The [termination measure](../SolveChess/Termination.lean) starts
  below 20,000 in both histories and decreases every ply.
* With one non-check, 4,302 replies suffice for eight attacking
  turns. The [deadline theorem](AllowanceFull.lean) combines this
  defense with a winning player for each color.
* With two non-checks, the tree grows to 238,747 replies. The
  [executable](../AllowanceReplay.lean) and a separate
  [python-chess replay](allowance.py) check the tree. This replay
  provides evidence about the shorter deadline only.

## Reproduce

The first command checks all six winning plans, the unlimited
checks-only result and one module of the 39 for the one-non-check
defense. It replays all three defensive trees in compiled Lean and
Python. It also tests a missing mating move and a tree that omits
legal attacks. The second command checks the full deadline theorem
in the kernel and matches the starts against the
[previous output](converge.md#reproduce). Omit the final path
to check the theorem without that large input.

```sh
KERNEL_JOBS=2 uv run --with chess==1.11.2 bash checks/allowance.sh python
FULL_ALLOWANCE=1 KERNEL_JOBS=2 uv run --with chess==1.11.2 bash checks/allowance.sh python .lake/choices/full/remaining.tsv
```

The manual workflow publishes `.lake/allowance/full/once.tsv` as
`allowance-requests`. Both replays check which rows were removed.
Untouched clocks and histories stay in the original order.

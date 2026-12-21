# A queen check that works on many boards

**One Lean proof covers a family of full-game defenses.** Two programs
independently replayed 585,349 different placements of all 32 pieces
that fit the same rule. Each placement has one legal opening history
for Black's defense and a second history for White's reflected defense.

This measures how widely a proof applies. It does not measure how close
the opening is to a solution. The rule covers 13 of the [151 defenses
we already knew](reuse.md). Scanning the 966,811 remaining requests
against both rules on this page found **zero** matches. Neither rule
matched any of the earlier 156,806 requests either. That scan included
46,340 White turns where a rule had to cover every legal continuation.

## What lets the queen keep checking?

| After 1.e4 e5 2.f3 Bc5 3.Ke2 Qh4 4.a3 Nc6 5.a4 | After 1.e4 e5 2.f3 Bc5 3.Ke2 Qh4 4.Nh3 Qf2+ |
| --- | --- |
| ![Black to move at clock zero. The arrow gives check on f2.](../docs/boards/cage-single.svg) | ![White to move at clock five. The knight on h3 can take the queen on f2.](../docs/boards/cage-knight.svg) |

Both positions are first occurrences. Only Black retains castling
rights and neither position has an en passant target.

On the left, the bishop on c5 protects f2. After **5...Qf2+** White
has to play 6.Kd3. Black can keep checking with 6...Qd4+ 7.Ke2 Qf2+.
The queen attacks from an adjacent square, so White cannot interpose.
On the right, **5.Nxf2** ends the sequence immediately. The rule has
to exclude the knight on h3 even though the knight never moves in
the successful line.

The [mask](../SolveChess/Cage.lean) lists the permitted contents of
each square. To prove that an attack always works, fill every square
that might block its path. To rule out an attack, remove every optional
blocker. These two tests let us reason about all matching boards without
enumerating arrangements of the other pieces.

The [checker](../SolveChess/CagePlan.lean) verifies each checking move,
rules out captures by other pieces and checks every king escape. A legal
reply must leave the same background and lead to another listed check.
The [bound](../SolveChess/CageBound.lean) supplies a playable strategy
that avoids losing at any clock and with any history. The opponent
may have a draw claim, so the conclusion permits a draw. The
[opening adapter](../SolveChess/Reflect/Cage.lean) lets a book use
the bound even when the requested clock is zero.

## What if the king has two escapes?

| White to move after 8...Qf2+ | Black to move after 9.Qf7+ |
| --- | --- |
| ![White can choose Kd1 or the marked Kd3. Black retains both castling rights.](../docs/boards/cage-choice.svg) | ![Black can choose Kd8 or the marked Kd6. White retains both castling rights.](../docs/boards/cage-choice-split.svg) |

Both checks are first occurrences at clock one with no en passant
target. On the left the castling rights are `kq`. On the right
they are `KQ`. The move orders are different.

* Left, 1.e4 e5 2.Qh5 Bc5 3.f4 Ne7 4.Ke2 Ng6 5.a3 Nh4 6.a4 Nf3
  7.a5 Qh4 8.a6 Qf2+. The knight on f3 protects e1. **9.Kd1 Qe1#**
  ends the game. **9.Kd3 Qd4+ 10.Ke2 Qf2+** returns to the diagram.
* Right, 1.e3 e5 2.e4 Qh4 3.Bc4 f5 4.Ne2 Ke7 5.Ng3 a6 6.Nh5 a5
  7.Nf6 a4 8.Qh5 a3 9.Qf7+. The corresponding choices are
  **9...Kd8 10.Qe8#** and **9...Kd6 10.Qd5+ Ke7 11.Qf7+**.

On each return the clock is five and this is the second occurrence.
The [kernel examples](Cage.lean) verify the opening pair, the two
legal king moves on the left, the return sequences in both directions
and the changed clock and count on the left. Removing the answer to
the second escape makes the [branching rule](../SolveChess/QueenCage.lean)
fail its check.

## What was counted?

The [search](cage.cpp) starts after 3...Qh4 in the first example,
keeps selected squares fixed and adds seven plies without captures.
It keeps one path per position key at each depth. This samples one
part of the opening. The count excludes the separate branching example.

| Stage | Count |
| --- | ---: |
| Position keys in the final layer | 962,166 |
| Candidates with a cooperative path to mate | 782,013 |
| Histories matching the single-escape rule, checked in both orders | 595,817 |
| Distinct direct placements, ignoring history, clock, castling and en passant | **585,349** |

The [Lean replay](../CageReplay.lean) checks a direct line of 13 plies
and a reflected line of 14 for every match. Both must end at the same
clock with corresponding repetition keys. The [reachability test](../SolveChess/CagePair.lean)
checks the moves and the automatic clock limit along the way. It counts
a projection of each history key. Fewer than five copies of every
projection excludes fivefold repetition. This conservative test can
reject some legal lines.

A cooperative route to mate proves the position is live. For example,
on the first board 5...Qg3 6.d3 Qf2# works if White cooperates. The
strategy proof separately handles every legal reply. The Lean kernel
checks the general rules and specific examples. The large count comes
from compiled Lean and an [independent python-chess replay](cage.py)
that must write the same ordered list of placements byte for byte.

## Reproduce

The short run tests the rules, the earlier 151 starts, rejection cases
and the three-ply layer with 738 distinct boards. The full run adds the
seven-ply layer. The last two commands use the [earlier replays](reuse.md#reproduce)
and check all stages of both plans, including positions with captures.

```sh
uv run --with chess==1.11.2 bash checks/cage.sh python
uv run --with chess==1.11.2 bash checks/cage.sh python full
lake build SolveChess.Reflect.Cage --wfail
.lake/build/bin/cage --scan .lake/loops/remaining.tsv
.lake/build/bin/cage --scan .lake/reuse/remaining.tsv
```

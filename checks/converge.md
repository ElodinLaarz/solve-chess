# When several checks leave the same question

The [previous search](guided.md) left 959,636 Black turns in the
direct opening, each paired with a White turn in the other opening.
We kept the opening moves fixed and looked for checks that leave
only one reply without a known mate.

| Step | Old requests removed | New requests added | Outstanding |
| --- | ---: | ---: | ---: |
| Two wins and a repeating defense | 3 | 0 | 959,633 |
| Several lines reach the same position | 1,316 | 590 | **958,907** |

The first three defenses are playable now. The other **726** net
removals are conditional. Each of the 590 new positions still needs
a full-game defense. We do not know whether all these positions are
defensible. None of the 590 keys was on the input list.

## Fifteen routes to one position

The defender can give check with a bishop or queen. In all 15 pairs
the opposing player can interpose a queen or a bishop. **The bishop
block loses to mate in one.** The queen block reaches the same key
in all 15 direct histories and its reflection in all 15 other histories.

| White to play after 6...Bb4+, clock two | Black to play after 7.Bb5+, clock two |
| --- | --- |
| ![White can block with Qd3.](../docs/boards/converge-bishop.svg) | ![Black can block with Qd6.](../docs/boards/converge-bishop-split.svg) |

The left example starts 1.d4 e5 2.Qd3 Bb4+ 3.Kd1 Qh4 4.Qf3 Qxd4+
5.Nd2 Bxd2 6.Rb1 Bb4+. The right starts 1.e3 d5 2.e4 Qd6 3.Bb5+ Kd8
4.Qh5 Qf6 5.Qxd5+ Nd7 6.Bxd7 Rb8 7.Bb5+. These are two of the
histories in the six pairs where the last check is a bishop move.

| White to play after 6...Qxd4+, clock zero | Black to play after 7.Qxd5+, clock zero |
| --- | --- |
| ![White can block with Qd3 after the capture.](../docs/boards/converge-queen.svg) | ![Black can block with Qd6 after the capture.](../docs/boards/converge-queen-split.svg) |

Nine pairs put the queen capture last. On the left the moves are
1.d4 e5 2.Qd3 Bb4+ 3.Kd1 Qh4 4.Nd2 Bxd2 5.Rb1 Bb4 6.Qf3 Qxd4+.
On the right they are 1.e3 d5 2.e4 Qd6 3.Bb5+ Kd8 4.Qh5 Nd7
5.Bxd7 Rb8 6.Bb5 Qf6 7.Qxd5+.

The diagrams in each column show identical placements. Only the
clocks and histories differ. All four positions are first occurrences,
with castling rights `kq` on the left, `KQ` on the right and no en
passant target. The queen previously stood on d3 or d6, but captures
have changed the board. Its return is a first occurrence.

* On the left 7.Bd2 allows 7...Qxd2#. The other choice is **7.Qd3**.
* On the right 7...Bd7 allows 8.Qxd7#. The other choice is **7...Qd6**.

The queen block takes the clock from two to **three** in the first
pair and from zero to **one** in the second. We keep the earlier
arrival. A defense that works only from clock three leaves nine
pairs uncovered.

### What follows from a defense at clock one?

[Converge.sound](../SolveChess/Reflect/Converge.lean) proves that the
queen block preserves the exact game value at the checked position.
The defender might have an even better move before giving check.
The proof makes no equality claim across the two different clocks.

[QueenBlock.sufficient](../SolveChess/Reflect/ConvergeData.lean)
takes an arbitrary Black non-losing strategy for the direct arrival at
clock one. It rules out a forced win for the opposing player at every
one of the 30 original starts. Each history has only single occurrences,
so the winning test has no blocked keys. An attacking win at clock three
would also work at clock one, by [clock monotonicity](../SolveChess/ClockProfile.lean).

## A defense that can repeat

| White to play after 6...Qf5+, clock four | Black to play after 7.Qf4+, clock four |
| --- | --- |
| ![First visit with the queen checking from f5.](../docs/boards/converge-first.svg) | ![First visit with the queen checking from f4.](../docs/boards/converge-first-split.svg) |

On the left, 1.d4 e5 2.Bh6 Bb4+ 3.Nd2 Bxd2+ 4.Kxd2 Nxh6 5.Kd3 Qg5
6.Ke4 Qf5+ gives White two escapes. **7.Ke3** loses to 7...Qf4+
8.Kd3 Qxd4#. After **7.Kd5 Qe6+**, 8.Kc5 loses to 8...Na6+ 9.Kb5
Qc6+ 10.Ka5 b6#. The king can instead return with 8.Ke4.

On the right the moves are 1.e3 d5 2.e4 Bh3 3.Bb5+ Nd7 4.Bxd7+
Kxd7 5.Nxh3 Kd6 6.Qg4 Ke5 7.Qf4+. Here 7...Ke6 loses to 8.Qf5+
Kd6 9.Qxd5#. After 7...Kd4 8.Qe3+ the other losing route runs
8...Kc4 9.Na3+ Kb4 10.Qc3+ Ka4 11.b3#.

| White to play after 8...Qf5+, clock eight | Black to play after 9.Qf4+, clock eight |
| --- | --- |
| ![Second visit after the king returned to e4.](../docs/boards/converge-repeat.svg) | ![Second visit after the king returned to e5.](../docs/boards/converge-repeat-split.svg) |

After 8.Ke4 Qf5+ on the left or 8...Ke5 9.Qf4+ on the right,
the checked position has occurred twice. The moves back to d5 and
d4 would also produce a second occurrence. Neither can be used to
claim a third occurrence yet. The players can reuse the same replies
while play continues. Castling rights remain `kq` on the left and
`KQ` on the right, with no en passant target.

The two other independent defenses force mate within **23 plies**
including the first move. The three graphs contain 232 distinct
keys in the direct orientation.

## How the larger reduction works

1. The [search](converge.cpp) tries up to eight checks. At each
   check it tries to prove mate within five checking moves after
   each legal response. If exactly one response remains, follow it.
   A return to an earlier check can close a defense.
2. Group the remaining routes by the complete repetition key,
   including the turn, castling rights and effective en passant
   target. Material and short tactical searches help select groups.
   They provide no guarantee about the outcome. Each selected
   group needs at least two distinct sources.
3. Retain one actual arrival at the earliest clock per group.
   Append those requests to the previous list and run the
   [Lean checker](../Reuse.lean) and the [independent audit](reuse_audit.py).
   Both must cover every removed request. The unchanged rows and
   the newly added rows must all survive the audit.
4. The [exporter](converge.py) creates a [separate local table](../SolveChess/Reflect/ConvergeBatch.lean)
   for each route. Only the group's one target can be an external
   answer. Within a route a shared position keeps the earliest
   clock. [Converge.players](../SolveChess/Reflect/ConvergePlay.lean)
   combines the tables with a supplied defense for the targets.
   One player per color handles every branch, starting before the
   first check.

The 590 new requests have clocks zero (392), one (64), two (126)
or three (8). The replay counts 2,268 proposed replies and 2,460
opposing moves, including visits to shared prefixes. The full
file comparison and counts are executable checks. The individual
certificates and their composition are separate Lean proofs.

## Reproduce

The small run checks the three independent pairs and the 15 routes
above. It tests two damaged plans, one missing a mating reply and
one with a genuine but too-late arrival. To repeat the search on the
[previous output](guided.md#reproduce), pass its file as a second
argument. With `KERNEL_JOBS` set the full run also compiles all 59
modules for the 590 groups and checks their [assembly](Converge.lean).

```sh
uv run --with chess==1.11.2 bash checks/converge.sh python
KERNEL_JOBS=2 uv run --with chess==1.11.2 bash checks/converge.sh python .lake/guided/full/remaining.tsv
```

The manual workflow publishes `.lake/converge/full/remaining.tsv` as
`converged-requests`. Each row gives the halfmove clock and direct
opening history.

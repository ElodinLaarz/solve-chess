# When several checks leave the same question

The [previous search](guided.md) left 959,636 Black turns in the
direct opening, each paired with a White turn in the other opening.
We kept the opening moves fixed and looked for checks that leave
few replies without a known mate.

| Step | Old requests removed | New requests added | Outstanding |
| --- | ---: | ---: | ---: |
| Two wins and a repeating defense | 3 | 0 | 959,633 |
| One surviving reply per check | 1,316 | 590 | 958,907 |
| Up to three surviving replies | 128 | 83 | **958,862** |

The first three defenses are playable now. The other **771** net
removals are conditional. Each of the 673 new positions still needs
a full-game defense. We do not know whether all are defensible.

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

## When the opponent has several replies

Two checks can share one destination even when their other replies
differ. We count a destination once at the earliest clock for any
route reaching it. A group saves work only if it replaces more
starts than it adds destinations.

The exploratory search considered checks with up to four remaining
replies. It discarded positions with poor material or short tactical
threats, then repeatedly removed checks that needed a destination
no other start could reach. For groups with at most 16 destinations
it tried subsets, counting each start once if a check could cover
all its replies within the subset. This was a heuristic search.
Larger groups and other defensive moves may also save work.

The [saved hints](choices.tsv) give only each clock, starting history
and proposed checking move. To verify the result, the [replay](choices.py)
generates every legal response. Four allow mate in one. Of the 128
checks, 24 leave one reply, 89 leave two and 15 leave three. Together
they give 247 visits to 83 distinct destinations. Their clocks are
zero (23), one (49), two (9) and four (2). Even the checks with one
reply can help when that reply is also available after another check.

The [assembly test](Choices.lean) joins the 32 new groups to the
earlier 590. Lean checks the branches and combines both players
under the assumption of a defense at the shared targets. A separate
count checks that the 1,444 source keys and 673 target keys are all
distinct. The two replays check the unchanged rows of the large file.

### Can people work on the targets independently?

Yes. [Converge.individual](../SolveChess/Reflect/ConvergePlay.lean)
proves that a common defense bound exists exactly when each target
admits a non-losing strategy in **either** recorded move order.
One target can use Black in the direct line, another White in the
reflected line. The strategies can depend on the actual histories.
The test replays both prefixes for each target, checks that no key
repeats within either history and excludes a target already lost
by checkmate.

The reverse implication uses the exact winning clock threshold.
If it exceeded the requested clock, the attacker would win at both
histories, contradicting that target's defense. The threshold is
defined by an exhaustive search. This establishes existence and
leaves the task of finding efficient players open.

## Reproduce

The small run checks the three independent pairs and the 15 routes
above, plus all 32 groups with multiple targets. Three damaged plans
omit a mating reply, use a genuine but too-late arrival or omit one
of three required targets. To repeat the search on the
[previous output](guided.md#reproduce), pass its file as a second
argument. With `KERNEL_JOBS` set the full run also compiles all 59
modules for the 590 groups and checks their [assembly](Converge.lean).

```sh
uv run --with chess==1.11.2 bash checks/converge.sh python
KERNEL_JOBS=2 uv run --with chess==1.11.2 bash checks/converge.sh python .lake/guided/full/remaining.tsv
```

The manual workflow publishes the intermediate file as
`converged-requests` and `.lake/choices/full/remaining.tsv` as
`choice-requests`. Each row gives the halfmove clock and direct
opening history.

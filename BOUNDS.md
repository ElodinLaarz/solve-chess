# Checking a solution one position at a time

**Give each position a bound on the last halfmove clock at which a side
still wins. Compare each bound only with the bounds one move away.** Lean
proves that a table passing this check agrees with the
[exhaustive search](HISTORY.md). The check is a single pass over the
table. The strategies read the table and never search.

The opening outcome remains unknown. This changes what a proof of it
would look like. It would be a table and a pass over that table.

## What the search could not do

[`Frozen.wins`](SolveChess/Frozen.lean) settles a position by exploring
every continuation. It does no caching, so checking one stored
[clock byte](HISTORY.md#one-byte-for-all-clocks) repeats that work, and
`Frozen.attack` repeats it on every move it plays. A result that takes an
exponential search to confirm is hard to share between lines.

## Two kinds of bound

Fix an attacker and the [set of blocked keys](HISTORY.md#the-general-reduction).
At the opening that set is empty.

- A **lower bound** `lo p` says the attacker wins at every clock below
  `lo p`. Zero claims nothing.
- An **upper bound** `hi p` says the attacker does not win at any clock
  from `hi p` on, unless the attacker has already mated. 150 claims nothing.

Each bound must pass a condition that looks one move ahead.

| Bound | Attacker to move | Defender to move |
| --- | --- | --- |
| Lower | One legal move keeps the bound | Every legal move keeps the bound |
| Upper | Every legal move is stopped | One legal move stops the win |

A move **keeps** a lower bound if it mates. Otherwise it must reach an
unblocked position. After a capture or pawn move, that position needs any
positive bound. After a quiet move it needs a strictly larger bound, and
the current bound can be at most 99.

A move **stops** the win if it does not mate and one of these holds.

- The destination is blocked, so the defender can claim a repetition.
- It is a capture or pawn move and the destination has upper bound zero.
- It is a quiet move and the destination's bound is at most `hi p + 1`.
- It is a quiet move and `hi p` is at least 99. The move reaches
  halfmove 100 and the defender can claim.

The remaining cases cover the 75-move limit, the claim at 100 on the
defender's turn, positions with no legal move and nonadjacent kings alone.
[`LowerOK` and `UpperOK`](SolveChess/Bounds.lean) state all of this.

## Why repeated positions cause no trouble

The same position can occur many times in a game, and a naive rule such
as "a position is won if some move reaches a won position" has circular
solutions. The clock removes the circle. A quiet move raises the clock and
a capture or pawn move lowers the [board potential](SolveChess/Termination.lean),
so **a position and clock never repeat along a line**.

`Frozen.wins` already terminates for this reason. One induction on the
same measure proves both results.

- [`lower_sound`](SolveChess/Bounds.lean). If the condition holds at every
  position, the attacker wins at every clock below each lower bound.
- [`upper_sound`](SolveChess/Bounds.lean). If the condition holds at every
  position, the attacker fails at every clock from each upper bound on.

A defense needs no separate argument about staying safe forever, and a win
needs no separate ranking. Equal lower and upper bounds give the exact
value at every clock.

## A worked example

White has king c6 and queen h2. Black has king a7. White is to move with
no earlier occurrence of either position shown. The boards differ in the
clock and in whose move it is.

| Clock 97. `Qc7+` wins | Clock 98. After `Qc7+` Black declares `Ka8` |
| --- | --- |
| ![White to move at halfmove 97 with king c6 and queen h2 against king a7. The arrow marks Qc7+.](docs/boards/bound-win.svg) | ![Black to move at halfmove 99 with the white queen on c7 giving check. The arrow marks Ka8, which would reach halfmove 100.](docs/boards/bound-hold.svg) |

Four entries certify the win. Each quiet move raises the bound by at
least one.

| White | Black | To move | Lower bound | Why it passes |
| --- | --- | --- | ---: | --- |
| Kc6, Qh2 | Ka7 | White | 98 | `Qc7+` reaches 99 |
| Kc6, Qc7 | Ka7 | Black | 99 | `Ka8` and `Ka6` both reach 150 |
| Kc6, Qc7 | Ka8 | White | 150 | `Qb7#` |
| Kc6, Qc7 | Ka6 | White | 150 | `Qb6#` |

A bound of 98 means a win at clocks 0 through 97. The root cannot claim
99, because a quiet move from 98 arrives at 99 and Black's reply would
reach 100.

The defense table has 28 entries. The root has upper bound 98. Each of
the 27 positions after a White move has upper bound 99, because Black has
a quiet king move there and can declare it.

[`BoundExamples`](SolveChess/BoundExamples.lean) proves three results
from these tables.

- `win`. White wins at any clock up to 97. The root may have occurred up
  to four times. Each of the other three positions may have occurred once.
- `hold`. From clock 98 Black draws after **any** history.
- `boundary`. The search wins at 97 and fails at 98.

The six-ply shuffle in [the plan](PLAN.md#one-board-three-histories)
violates the precondition of `win`. It has already visited the position
after `Qc7+` twice.

## Playing from a table

[`Bounds.attack`](SolveChess/BoundPlay.lean) plays the first legal move
that keeps the lower bound. [`Bounds.defend`](SolveChess/BoundPlay.lean)
claims when it can and otherwise plays the first move that stops the win.
Each turn costs one pass over the legal moves.

- `attack_wins` needs the clock below the bound. Every other key with a
  claim must have occurred at most once.
- `defend_safe` needs the clock at or above the bound. With the empty
  blocked set it holds for every history.

Both proofs follow [`FrozenPlay`](SolveChess/FrozenPlay.lean) with the
bound in place of the searched cutoff.

## An index that needs no proof

A [`Table`](SolveChess/BoundTable.lean) stores entries and a function
that proposes an index for a key. A lookup counts only if the stored key
equals the requested key. A hash table or any other index can therefore
be used without proving anything about it. A wrong index can only hide
entries.

The checks also require the index to find every stored entry with its own
bound. Without that, an entry the index never returns would be skipped,
and a table could pass while proving nothing about it. With it,
`entry_wins` and `entry_fails` cover every entry of an accepted table.
A table holding two different bounds for one key is rejected for the
same reason.

Keys are compared square by square with `sameKey`. The derived equality
test transports a proof along the board equality. The kernel cannot
evaluate that when two equal boards were built by different moves.

## Rules beside tables

A table lists positions. A rule gives a bound to every position that
fits a description, with a single proof.

- **A lone king never wins.** [`loneKing`](SolveChess/LoneKing.lean)
  gives the upper bound zero wherever a side has no piece except kings.
  No legal move by either side gives that side a second piece. A king
  can only check from an adjacent square, where it would stand in check
  itself, so the move would be illegal. `loneKing_ok` proves the local
  condition for every raw position, including boards with several kings.
- **A defense table is a bound.** [`ofDefense_ok`](SolveChess/BoundRules.lean)
  shows that every valid [defense table](SolveChess/Defense.lean) is an
  upper bound of zero wherever it applies. That format ignores the clock.
  It is the special case of a bound that holds at every clock.

Bounds from different sources combine. Raising the lower bounds of other
positions keeps a local condition true, and so does lowering their upper
bounds. So the larger of two valid lower bounds is valid, and the smaller
of two valid upper bounds is valid. `Table.checkLowerWith` and
`Table.checkUpperWith` check a table whose entries lead into positions
that only a rule or another table covers.

## Two complete draws

A draw needs a guarantee for each side. [`DrawExamples`](SolveChess/DrawExamples.lean)
builds two values of `SolutionFrom` with executable strategies for both.

- `BoundExamples.drawFrom98`. The queen ending above is a draw from
  halfmove 98 after any history. The 28-entry table gives Black's
  guarantee. The lone-king rule gives White's.
- `Corner.solution`. Each of the 1,910 [corner positions](PLAN.md#calibrate-the-checker-on-the-corner-defense)
  is a draw at every clock and after every history. Before this, only
  Black's guarantee was proved.

## Limits

- The check verifies a table. It does not find one.
- Lean proves that an accepted table is correct. The converse is tested
  on examples and not yet proved. The exact table should pass,
  because the move that wins at the last winning clock also wins earlier.
- Kernel checking is slow. One local run took 4.8 s for the 4 entries and
  8.9 s for the 28. The compiled check of both takes under 0.1 s.

## Reproduce the results

Run the [standard checks](PLAN.md#reproduce-the-checks). The library build
has the kernel check both tables. `lake exe planChecks` also rejects five
bad tables and plays both strategies against every reply. Three of the
five hold a wrong or missing bound. The other two hide an entry from the
index.

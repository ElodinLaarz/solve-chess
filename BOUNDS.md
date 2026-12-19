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

White has king c6 and queen h2. Black has king a7. On the left White is
to move at clock 97. The right board follows `Qc7+` played from clock 98,
so the queen stands on c7, Black is to move and the clock reads 99.
Neither position has occurred before.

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

## Every three-piece ending

[`lake exe endings`](Endings.lean) solves a family of positions and checks
the result. A family is closed under captures and promotions. For a white
pawn it holds the pawn ending, the four endings a promotion can reach and
the bare kings.

A family lists both turns of every placement in which the side that just
moved is not in check, with every set of castling rights the board can
hold. Only a rook ending has such rights. A king on e1 with a rook on a1
or h1 adds 211 positions to it. No en passant capture exists with three
pieces. The run stops if any legal move leaves the listed positions.

**The solver is not trusted.** It iterates the bound equations until
nothing changes. [`Table.exactEntryOk`](SolveChess/Exact.lean) then checks
every entry. The index must find the entry with its own number, and the
number must satisfy both local conditions. `exact_ok` proves that an
accepted table is a valid lower bound and a valid upper bound at once.
Each stored number is therefore exact. By `exact_entry` the attacker wins
from a stored position at a clock exactly when the clock is below its
number.

`solveLone` turns a stored position into a complete solution at every
clock under three conditions. Black has only a king, the position is not
checkmate, and the game starts there with no earlier occurrences. Other
histories need the conditions of `Table.attack_wins` and
`Table.defend_safe`.

One local run on 24 threads gave these results. Positions count both turns.

| Family | Positions | Won, attacker to move | Won, defender to move | Mates | Check time | Entries per second |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| KQK and KK | 375,676 | 144,508 | 200,896 | 364 | 13.6 s | 27,700 |
| KRK and KK | 406,547 | 175,265 | 201,808 | 216 | 10.2 s | 39,800 |
| KBK and KK | 424,452 | 0 | 0 | 0 | 9.1 s | 46,500 |
| KNK and KK | 436,664 | 0 | 0 | 0 | 8.5 s | 51,600 |
| KPK, KQK, KRK, KBK, KNK and KK | 1,953,019 | 444,733 | 500,308 | 580 | 50.6 s | 38,600 |
| The same family with a black pawn | 1,953,019 | 444,733 | 500,308 | 580 | 50.1 s | 39,000 |

- **Every position is accepted.** Each run also raises one bound by one
  and confirms that the check rejects the copy. It confirms that the
  index shows the changed entry, and that an index hiding every entry is
  rejected.
- **The longest wins match the known values.** With White to move and no
  capture or pawn move available, a bound of `102 - 2d` means mate in `d`
  moves for `d` of at least 2. The smallest positive bounds are 82 with
  the queen and 70 with the rook, which are mate in 10 and mate in 16.
- **The queen wins from every position with White to move.** All 144,508
  such positions have a positive bound.
- **A lone bishop or knight never wins.** Every position in those two
  endings has bound zero and none is a mate.
- **A castling right rarely matters.** Of the 211 rook positions with a
  right, 205 are wins. White is to move in 97 of them and wins all 97.
- **The mirror family agrees.** Solving for Black with a black pawn
  reproduces every count.
- **The side with the lone king never wins.** That follows from the
  [rule](#rules-beside-tables) with no table.

The table above used the reference move generator. With
[`fastLegalMoves`](SolveChess/FastMoves.lean) and one lookup per move the
check runs three to four times faster and every count is unchanged.

| Family | Check with `legalMoves` | Check with `fastLegalMoves` | Entries per second |
| --- | ---: | ---: | ---: |
| KQK and KK | 13.6 s | 3.2 s | 117,900 |
| KRK and KK | 10.2 s | 3.1 s | 129,500 |
| KPK, KQK, KRK, KBK, KNK and KK | 50.6 s | 14.2 s | 137,500 |

The whole pawn run with both starts fell from 2 min 24 s to 45 s.
Lookups now cost more than move generation.

**The two generators list the same moves in different orders.**
`fastLegalMoves_perm` proves that the fast list is a permutation of the
reference list, with no move twice. The check needs membership only, so
the order cannot change a verdict. The size of a certificate does depend
on a tie-break. `Bounds.attack`, `Bounds.defend` and the
[certificates below](#from-a-start-to-a-certificate) take the first
accepted move in the order of `legalMoves`, whichever generator checks
the table. The fast runs reproduce both certificate sizes. A strategy
that read the fast list would pick other moves, and its `C` would be a
different measurement.

The runs also play sampled wins from their last winning clock against
the reply that leaves the smallest bound. Every sampled game ends in mate.

The runs print one position with the smallest positive bound. In both,
White is to move and wins at every clock below the bound.

| Queen. Bound 82, mate in 10 | Rook. Bound 70, mate in 16 |
| --- | --- |
| ![White to move with king a1 and queen b2 against king f5.](docs/boards/ending-queen-longest.svg) | ![White to move with king a1 and rook b2 against king c3, which attacks the rook.](docs/boards/ending-rook-longest.svg) |

### From a start to a certificate

A solution from one start needs far fewer positions than the ending
holds. The side with the guarantee plays one move per position and the
other side plays all of them. `lake exe endings P --start` extracts that
set from the solved table and checks it as a table of its own, with the
reference conditions and no entries outside the set.

| Start | Result | Reachable keys N | Certificate C | log C / log N |
| --- | --- | ---: | ---: | ---: |
| Ke1 and Pd2 against Ke8, White to move | White wins below clock 92 | 818,905 | 5,658 | 0.63 |
| Ke1 and Pa4 against Ka8, Black to move | Draw | 805,449 | 251 | 0.41 |

**`N` is an upper bound on the keys a game can reach.** It counts the
keys reachable from the start in the position graph, and the walk stops
where the game has ended on the board. That means checkmate, stalemate,
bare kings, and a lone bishop or knight, which a promotion can leave.
The walk ignores the clock, repetition and any other dead position, so
a real game may reach fewer keys. The solver's own graph plays on after
a promotion to a bishop or knight. It holds 1,449,714 and 1,436,454 keys
from these starts.

| Kings and a white d-pawn | The corner defense |
| --- | --- |
| ![White to move with king e1 and pawn d2 against king e8, at clock 0.](docs/boards/start-d-pawn.svg) | ![Black to move with king a8 against king e1 and pawn a4, at clock 0.](docs/boards/corner-draw.svg) |

Neither position has occurred before. On the left White wins from any
clock up to 91. On the right the 251 entries are Black's defense. White's
guarantee needs no entries, because Black has only a king. The arrow on
the right marks `Kb8`, the move of the earlier [corner rule](PLAN.md#calibrate-the-checker-on-the-corner-defense).
The [251-entry certificate](SolveChess/PawnDefense.lean) instead plays
`Ka7`. Its draw proof covers every clock and history at this position.

![Black plays Ka7 in the extracted defense at clock zero with one occurrence.](docs/boards/extracted-defense.svg)

The holder plays the first move the table accepts, so each `C` is an
upper bound on the smallest certificate. `C` still counts entries after
a promotion to a bishop or knight, because the checker has no rule yet
for those dead positions. The [corner table](PLAN.md#calibrate-the-checker-on-the-corner-defense)
covers the whole family with 1,910 rows. One start needs 251.

### How one pass suffices

The reference conditions ask whether the attacker has mated after each
move. Answering that directly would generate the legal moves of every
successor. Instead a mated position carries the label 150 with the
defender to move, and the check verifies the label at each entry. A
later entry reads it from the table. Each entry then needs one list of
legal moves and one lookup per move.

### What an accepted run means

The full material searches ran in compiled code. Under the
[project's trust rules](README.md#lean-4-formalization) a compiled run
tests a table. A separate kernel check certifies a particular result.
For the extracted pawn defense, the kernel checked all 251 rows, the
bound at the start and the draw with both strategies. The first
single-batch check took 73 seconds locally. The current proof checks
eight rows at a time to reduce peak memory. It passed with
`lake env lean -j1 -M2048 SolveChess/PawnDefense.lean`.

[Completeness of the exact checker](SolveChess/ExactComplete.lean)
requires a correct move generator and a table closed under every legal
move. Under those assumptions `Table.accepted_iff` says the test passes
exactly when each row is visible and its number counts the winning
clocks in 0-149. The proof checks moves at the last winning clock and
the first failing clock, handling the endpoints separately. Mates score
150 with the defender to move. The 251-row defense uses a one-sided
check and needs no such closure.

## Two pawns on one file

**[Lean proves a draw](SolveChess/Duel/Proof.lean) for this position
with any halfmove clock and repetition history.** White has a strategy
against every Black reply and Black has one against every White move.

| Fresh start, clock 0 | After 42 plies from the opening, clock 2 |
| --- | --- |
| ![White to play with the kings and d-pawns on their starting squares.](docs/boards/pawn-duel.svg) | ![The same position after Black returned the king to e8.](docs/boards/pawn-duel-reached.svg) |

Both have White to move, one occurrence of the current position, no
castling rights and no en passant target. On the right the history
includes 42 earlier positions. The [replay](SolveChess/Duel/Route.lean)
checks every exchange and rules out earlier automatic endings. For
dead positions it uses a cooperative continuation to checkmate. If
mate is still possible at the end of the exchanges, it was possible
all along. Neither player has to cooperate in the draw proof itself.

The two pawns cannot pass each other or capture anything while both
are on the board. There are 15 choices of ranks with White behind
Black on the d-file. After a king takes one pawn the survivor can
advance and promote. The experiment lists 181,240 positions with
one or both pawns, and 3,417,350 including bare kings and all four
promotion choices for each side. The solver checks for missing
successors and runs the exact table test separately for each attacker.
The observed peak working set was about 5 GiB.

| Positions stored | Black's defense against White | White's defense against Black | Total |
| --- | ---: | ---: | ---: |
| Tables alone | 283,540 | 305,747 | 589,287 |
| With the lone-king rule | 279,816 | 296,379 | 576,195 |
| With both material rules | 8,194 | 13,911 | 22,105 |
| After pruning the two defenses | 3,905 | 5,166 | 9,071 |

The first three runs used the same choice of moves. Each defense stores
a zero upper bound at every retained key. Removing destinations covered
by the two proved rules saves 96.2% of the rows.

[Pruning](SolveChess/Prune.lean) can change which moves the defender
plays. Withdraw a row and work backwards. A lost reply removes its
parent immediately on the attacker's turn. On the defender's turn the
parent survives as long as another move works. Undo a trial that loses
the start. Keep the smallest table from eight deterministic orders and
recheck it from scratch. This saved a further 59% of the remaining
rows. We have no proof of minimality.

The [minor-piece rule](SolveChess/Minor.lean) explains most of the
savings. A checking bishop or knight cannot attack a square one step
horizontally or vertically from the checked king. Pick one neighbor
in each direction, even in a corner. A king guarding both would touch
the checked king, leaving the last mover in check. At least one escape
exists. No legal move can increase the material, so checkmate stays
impossible. This argument requires at most one minor **in total**.

The [combined checker](SolveChess/MaterialDraw.lean) uses each table
with the two material rules, verifies the requested starting bound
and excludes mate there. Each side must meet its obligations against
every opposing reply. The [small replay](checks/Material.lean) tests
a capture where the lone-king rule alone would miss the draw.

The [compact data](SolveChess/Duel.lean) divide the 9,071 rows into 71
groups by side to move and placement of the non-king pieces. One bit
per pair of king squares marks the covered positions. The [group
checker](SolveChess/Bands.lean) compares the entire reconstructed key.
The [sparse checker](SolveChess/SparseBands.lean) proves the same
obligations using a list that contains every occupied square. To
compare two boards it checks the union of the lists. To check a move
it includes the destination and accounts for the rook in castling.
[Lean proves](SolveChess/Support.lean) that this gives exactly the
same legal moves, even if the list has repeated or empty squares.

The kernel checks the [defense against White](SolveChess/Duel/White.lean)
and the [defense against Black](SolveChess/Duel/Black.lean) in small
batches. Each batch splits off some attacking king squares. The last
batch checks the entire remaining list, so changing the batch size
cannot skip a position. A local run with one Lean thread and
`-M1600` took about three and five minutes respectively. These times
exclude finding the defenses. The compiled test is faster.

```sh
lake build SolveChess.Duel.Proof --wfail
lake env lean -j1 -M2048 -DwarningAsError=true checks/Duel.lean
lake build endings --wfail
lake exe endings check-duel
```

To reproduce the search, export both defenses in records tagged
`row+rules`. The verifier rebuilds indexes from those records and
ignores the result summaries. The last command exports the built-in
groups in the same format. Compare sorted records since grouping
changes the order. Use `duel-full` in place of `duel` to measure
the baseline with tables alone.

```sh
lake exe endings duel --rows > .lake/duel.tsv
lake exe endings shrink-duel .lake/duel.tsv > .lake/small.tsv
lake exe endings verify-duel .lake/small.tsv
lake exe endings check-duel --rows > .lake/grouped.tsv
```

### Reusing a defense after a capture

![White in check. The king on a1 can capture the black queen on b2.](docs/boards/duel-capture.svg)

Here a second legal game has reached move 25 with the clock at four.
The two games share their first 28 plies. White's only legal move
in the diagram is `Kxb2`. With a pawn on each side, the
material rules leave the result open. The position after the capture
already belongs to both checked defenses, away from their original
start. [One new row per side](checks/Duel.lean) proves the draw
from the diagram. The test plays the capture and Black's reply.
Lean proves that a winning strategy from the opening, for either
side, must deviate on one of its own turns from each of these games.

The [forward search](SolveChess/Frontier.lean) can stop at any bound
proved earlier. Each new table still has to cover its own required
replies. The final check asks whether both combined bounds apply at
the target clock and rules out checkmate there. An empty new table
can pass its local checks while leaving the target uncovered.

## Limits

- The solver stores each position in full. That fits three pieces.
  A four-piece ending has up to 30 million placements and needs an
  index computed from the squares.
- A table with a missing successor can contain correct labels and still
  lack the evidence to justify them. The converse above requires closure.
- Kernel checking is slow. One local run took 4.8 s for the 4 entries and
  8.9 s for the 28. The compiled check handles about 1,200 to 1,700
  entries per second on each of 24 threads with the reference move
  generator and about 4,900 to 5,700 with `fastLegalMoves`.
- An attack using the empty blocked set needs a separate check for past
  repetitions. A defense against that attack applies with any history.

## Reproduce the results

Run the [standard checks](PLAN.md#reproduce-the-checks). The library build
has the kernel check both queen tables. `lake exe planChecks` also rejects
five bad tables and plays both strategies against every reply. Three of
the five hold a wrong or missing bound. The other two hide an entry from
the index.

```sh
lake exe endings Q
lake exe endings R P p
lake exe endings P --start "4k3/8/8/8/8/8/3P4/4K3 w" --start "k7/8/8/8/P7/8/8/4K3 b"
```

To compare the kernel-checked defense with the extracted rows, run the
following commands after building the library and `endings`. The
`--rows` flag adds tab-separated records to the report. Each gives the
attacker, start, stored position and bound. The test compares every
record for the selected defense, independent of row order.

```sh
lake exe endings P --start "k7/8/8/8/P7/8/8/4K3 b" --rows > .lake/pawn-rows.tsv
lake env lean -DwarningAsError=true checks/Export.lean
```

Upper case is a white piece and lower case a black one. The queen
and rook runs together take about 20 s on 24 threads and the pawn run
about a minute.

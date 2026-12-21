# Checking a solution one position at a time

**Give each position a bound on the last halfmove clock at which a side
still wins. Compare each bound only with the bounds one move away.** Lean
proves that a table passing this check agrees with the
[exhaustive search](HISTORY.md). The check is a single pass over the
table. The strategies read the table and never search.

The opening outcome remains unknown. This changes what a proof of it
would look like. It would be a table and a pass over that table.

Six small starts now have results that pass that check [inside Lean's
kernel](#replaying-a-certificate-in-the-kernel). They include a win with
two pawns against one and a draw with two pawns on each side, both found
by [searching for one side alone](#searching-for-one-side-alone).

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
a promotion to a bishop or knight. These measurements predate the
[minor material rule](SolveChess/Minor.lean) for those dead positions. The [corner table](PLAN.md#calibrate-the-checker-on-the-corner-defense)
covers the whole family with 1,910 rows. One start needs 251.

### Smaller certificates

**The first accepted move is rarely the cheapest.** Each run also extracts
a second certificate from the same solved table and checks it as a table
of its own.

- **A defense stops at the lone-king rule.** Where the attacker has only
  a king, the [rule](#rules-beside-tables) gives the bound and the
  certificate needs no entry. The check reads the table beside the rule.
- **The holder prefers what is already covered.** Among its accepted
  moves it takes a position the rule covers, then one the certificate
  already lists, then the one with the lowest score.
- **The score counts entries a few plies ahead.** The holder's own turn
  takes the cheapest move and the other turn adds every reply. The run
  tries the score 0, 1, 2, 3, 4, 6 and 8 plies deep and keeps the
  smallest certificate.

| Start | First accepted move | Second certificate |
| --- | ---: | ---: |
| Ke1 and Pd2 against Ke8, White to move, a win | 5,658 | 5,794 |
| Ke1 and Pa4 against Ka8, Black to move, a draw | 251 | 183 |
| [A pawn each](#a-pawn-on-each-side), White attacking | 283,540 | 3,919 |
| A pawn each, Black attacking | 305,747 | 2,048 |

The walk did not improve on the win. For the defenses it cut the entries
by 27% with one pawn and about 99% with two. **No size here is known to
be minimal.** The best depth differs from start to start, and the sizes
at the seven depths range from 2,048 to 16,821 for one table.

**The choice of move saved far more than the rule.** Each run also
reports the two ideas apart, as walks that were not checked as tables.

| Two-pawn start | White attacking | Black attacking |
| --- | ---: | ---: |
| First accepted move | 283,540 | 305,747 |
| The same moves, stopping at the rule | 279,816 | 296,379 |
| Preferring covered positions, without the rule | 10,203 | 9,169 |
| Both, as checked | 3,919 | 2,048 |

With the moves of the first certificate the rule removes 1% to 3% of
the entries. A better choice of move removes about 97% with no rule.
The rule then cuts what is left by a factor of 2.6 to 4.5.

### A pawn on each side

`lake exe endings --from` takes a start in place of a list of pieces. It
lists every position play can reach from that start and solves the list
for each attacker. The walk follows every legal move and stops only where
no legal move exists or nonadjacent kings stand alone, so the family is
closed by construction.

![White to move with king e1 and pawn d2 against king e8 and pawn d7, at clock 0.](docs/boards/pawn-duel.svg)

Kings stand on e1 and e8 and pawns on d2 and d7. White is to move at
clock zero and no position has occurred before. **The start is a draw.**
Neither side wins at any clock.

- **The pawns block each other.** Neither pawn can pass the other on the
  d-file, and no capture can move one off it. A pawn promotes only after
  a king has taken the other pawn. Play therefore never reaches four
  pieces with a promoted piece. The walk lists 2,996,852 positions, made
  up of the pawn ending, both one-pawn families and bare kings.
- **Both exact tables pass.** For each attacker the check accepts all
  2,996,852 entries, with 350,744 wins to move, 420,614 wins with the
  defender to move and 580 mates. The two colors agree on every count.
  The start has bound zero for both.
- **Both defenses are checked.** Black's defense against White needs
  3,919 entries beside the lone-king rule and White's defense against
  Black needs 2,048. The first accepted move would need 283,540 and
  305,747.
- **N is 1,735,234.** That is the count of keys reachable before the game
  ends on the board, by the same convention as above. The two smaller
  certificates together hold 5,967 entries, so `log C / log N` is 0.60.

This start can no longer lean on the lone-king rule for a whole side.
Each side must stop the other from winning a pawn and promoting, so each
defense needs a table of its own.

| Measurement | One pawn, a draw | A pawn each, a draw |
| --- | ---: | ---: |
| Pieces | 3 | 4 |
| Keys reachable before the game ends, N | 805,449 | 1,735,234 |
| Entries in both defenses, C | 183 | 5,967 |
| log C / log N | 0.38 | 0.60 |

From one draw to the other `N` doubles and `C` grows 33 times, so
`log(C₂/C₁) / log(N₂/N₁) = 4.5`. **This compares two draws and is not a
step of the plan.** The corner draw is a separate benchmark, with Black
to move and the pawn on a4, and the two starts differ in more than size.

The [plan's first step](PLAN.md#which-experiments-could-change-the-plan)
adds Black's d-pawn to the [one-pawn win](#from-a-start-to-a-certificate).
From that win to this draw `N` grows 2.12 times and `C` grows from 5,658
to 5,967. That gives 0.07, below the 0.20 at which the plan would stop
scaling explicit tables after two such steps. Every `N` here counts keys
in the position graph. It is an upper bound on what legal games reach
and not an exact count, so both figures are proxies for the plan's test.

### Searching for one side alone

Add White's e-pawn and the pawns can capture and pass each other. Both
sides can then promote with pawns still on the board.

![White to move with king e1 and pawns d2 and e2 against king e8 and pawn d7, at clock 0.](docs/boards/pawn-two-one.svg)

White is to move at clock zero and no position has occurred before.
**The walk that solved the two-pawn start does not finish here.** It had
listed 6,016,498 positions 18 plies from the start when it reached its
limit, and the last full ply had added 2,401,794.

**A proof for one side needs less than the whole game.** The side that
holds the proof may give up moves and positions. The other side keeps
every legal move. `--win-for white` searches for White's win alone.

- **White gives up moves.** It never underpromotes and never makes a
  second queen.
- **White gives up positions.** Where White has only a king, or Black
  has a piece other than its king and pawns, the position counts as bound
  zero and the search does not go on from it.

Giving up can only lower the bounds the search finds, so every positive
bound is still a lower bound. Had the start come out at zero, the search
would have said nothing about the result. The [check of the certificate](#two-kinds-of-bound)
is the one used everywhere else. It tests each entry against every legal
reply by Black, promotions included.

**White wins.** The start has bound 150, so White wins at every clock
below 150 when the game begins there.

- The search covers 18,650,419 positions and 210,077,890 moves, up to 45
  plies from the start. 14,708,928 positions have a positive bound.
- The certificate has 90,403 entries and passes the reference conditions
  as a table of its own. The seven score depths gave 130,988, 165,189,
  165,189, 96,839, 95,455, 98,560 and 90,403 entries.
- The search took about 12 minutes on 24 threads and committed 13 GB.
  Each position is kept as the one number of its key, about 80 bytes in
  place of about 650 for a board stored as data.

The same search was run on starts with known results.

| Start, White to move | Two-sided result | Search for White's win | Positions searched | Entries |
| --- | --- | --- | ---: | ---: |
| Ke1 and Pd2 against Ke8 | White wins below clock 92 | Win below clock 92 | 413,301 | 5,794 |
| Ke1 and Pd2 against Ke8 and Pd7 | Draw | No win found | 511,528 | |
| Ke1, Pd2 and Pe2 against Ke8 | Not run | Win below clock 150 | 4,860,256 | 13,794 |
| Ke1, Pd2 and Pe2 against Ke8 and Pd7 | Did not finish | Win below clock 150 | 18,650,419 | 90,403 |

It reproduces the bound of the one-pawn win and finds nothing in the
draw.

**A defense can give up too.** `--hold-for black` searches for Black's
defense against White. Here the defender is the one that gives up.

- **Black never promotes.**
- **Black gives up positions.** Where White has a piece other than its
  king and pawns, the position counts as won for White at every clock.
- **White keeps every legal move.** Where White has only a king the
  [lone-king rule](#rules-beside-tables) gives zero and the search stops.

Giving up can only raise the bounds the search finds, so each is still an
upper bound. A start that comes out at zero has a defense that never
promotes and never lets the attacker promote. A start that comes out
above zero says nothing about the result.

| Pawns on neighboring files | Two pawns each |
| --- | --- |
| ![White to move with king e1 and pawn d2 against king e8 and pawn e7, at clock 0.](docs/boards/pawn-adjacent.svg) | ![White to move with king e1 and pawns d2 and e2 against king e8 and pawns d7 and e7, at clock 0.](docs/boards/pawn-four.svg) |

Both boards show White to move at clock zero with one occurrence. On the
left each pawn can capture the other or run past it. On the right all
four pawns can.

| Start, White to move | Positions searched | Entries against White | Entries against Black |
| --- | ---: | ---: | ---: |
| Ke1 and Pd2 against Ke8 and Pd7 | 152,874 | 3,919 | 2,048 |
| Ke1 and Pd2 against Ke8 and Pe7 | 436,232 | 3,436 | 955 |
| Ke1, Pd2 and Pe2 against Ke8, Pd7 and Pe7 | 9,577,550 | 98,766 | 50,268 |

**All three are draws.** Both searches of each start come out at zero,
and each certificate passes the reference conditions beside the
lone-king rule.

- **The first row repeats the two-pawn draw.** The [walk above](#a-pawn-on-each-side)
  listed 2,996,852 positions in about six minutes. Each of these searches
  lists 152,874 in about 4 seconds. The two certificates it writes match
  the earlier ones entry for entry.
- **The second row took about 8 seconds a side.** Its searches follow
  2,255,676 moves each.
- **The third row took about 4 minutes a side** on 24 threads. Its
  searches follow 54,519,498 moves each. The seven score depths gave
  235,188, 300,432, 229,144, 183,978, 143,567, 115,887 and 98,766 entries
  against White. Against Black they gave 375,187, 507,911, 451,670,
  121,684, 79,345, 54,773 and 50,268.

**A search can list less than the walk.** `--hold-for black --lazy` keeps
one move for the defender at each position and follows every move of the
attacker. A position is lost once the attacker has mated or can promote
there, once the attacker can move to a lost position, or once every move
of the defender leads to one. The defender then takes its next move. The
search ends when every position play can reach under the chosen moves
has been looked at and none is lost. Those positions, each with bound
zero, are the certificate, and its check is the one above. A poor order
of moves costs time and never soundness.

The defender gives up in two more cases here, each with the attacker to
move. It gives up when it has fewer pawns. It gives up when a pawn of the
attacker has a clear file, no pawn guards its way and the king is too far
to stop it.

| Start, White to move | Listed by the walk | Listed by this search | Entries it finds | Entries from the walk |
| --- | ---: | ---: | ---: | ---: |
| Ke1 and Pd2 against Ke8 and Pd7 | 152,874 | 40,564 and 43,951 | 9,459 and 10,616 | 3,919 and 2,048 |
| Ke1 and Pd2 against Ke8 and Pe7 | 436,232 | 15,225 and 9,175 | 3,807 and 2,230 | 3,436 and 955 |
| Ke1, Pd2 and Pe2 against Ke8, Pd7 and Pe7 | 9,577,550 | 1,020,576 and 1,468,578 | 190,444 and 278,780 | 98,766 and 50,268 |

Each pair gives the search against White and then the one against Black.
Every certificate in the table passes the reference conditions. The
kernel has replayed only those from the walk. On the six-piece start
this search lists six to nine times fewer positions than the walk. Its
certificates are larger, because it keeps the first defense it finds. It
runs on one thread and took 3 to 4 minutes for each side there.

![White to move with king e1 and pawns c2, d2 and e2 against king e8 and pawns c7, d7 and e7, at clock 0.](docs/boards/pawn-six.svg)

The board shows White to move at clock zero with one occurrence, no
castling rights and no en passant target.

**Three pawns each is not done.** With the c-pawns added the start has
eight pieces, and this search has not finished it. Its longest run
stopped with an out of memory error after 49 minutes. By its last
report it had listed 16,187,816 positions and looked at 12,000,000, of
which 6,694,421 were lost. The process had committed far more memory
than it used. Setting
every table to its full size at the start cut that excess on the
six-piece start from 5.3 GB to 0.2 GB. It did not on this one, where a
later run had committed 22 GB with 1.6 GB in use after 4 million
positions. Nothing is known about this start.

**The positions searched are not `N`.** `N` counts the keys play can
reach from the start. Nobody has counted it for the starts whose full
walk was never run or did not finish, so the growth test of
[the plan](PLAN.md#which-experiments-could-change-the-plan) cannot be
applied to these steps. Within the searches themselves, from the
one-pawn win to the three-pawn win the positions grow 45 times and the
entries 16 times, an exponent of 0.72. From the two-pawn draw to the
four-pawn draw the positions grow 63 times and the entries 25 times, an
exponent of 0.78.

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
lake build SolveChess.Duel.Proof SolveChess.Horizon.Cuts --wfail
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

## Replaying a certificate in the kernel

**The results for six starts are now theorems with no compiled check
behind them.** Add `--export DIR` to a run with one start and it writes
the smallest certificate that run checked as Lean modules. [`Replay`](SolveChess/Replay.lean)
gives the format and proves it sound.

**An export changes only its own modules.** The folder's path below the
package root gives the module name, so `./Certs/TwoPawn` and
`Certs/TwoPawn` are one export. Before it writes anything, the export
stops if the side's module or its folder holds a file that an earlier
export did not write. It then replaces its modules and removes the ones
the new certificate no longer needs. A search that finds no certificate
fails and leaves the folder as it was.

- **One number per position.** `keyCode` writes the board in base 16 and
  puts the turn, the castling rights and the en passant square in the
  low bits. `keyCode_inj` proves that two keys with one number are equal.
- **A search tree of bounds.** `Tree.find` compares numbers, which the
  kernel does natively, so a lookup takes a few steps per level. Nothing
  about the tree is trusted. A tree out of order can only hide entries.
- **One test per entry.** The test decodes the stored number, encodes
  the position again and compares. It then tests the local condition
  with `fastLegalMoves` and reads each successor's bound from the tree.
  `lowerB_sound` and `upperB_sound` connect the tests to `LowerOK` and
  `UpperOK`.
- **Bounds everywhere.** `Tree.lower_ok` and `Tree.upper_ok` conclude
  that the bounds the tree returns are valid at every position, beside a
  rule for upper bounds. `Bounds.attack` and `Bounds.defend` then play
  from the tree.

| Start | What the kernel proved | Entries | Theorems |
| --- | --- | ---: | ---: |
| Ke1 and Pa4 against Ka8, Black to move | [`Certs.Corner.solution`](Certs/Corner.lean). A draw at every clock and after every history | 183 | 63 |
| Ke1 and Pd2 against Ke8, White to move | [`Certs.DPawn.solution`](Certs/DPawn.lean). White wins at clock zero. `white_wins` covers every clock through 91 when the game starts there | 5,658 | 2,047 |
| Ke1 and Pd2 against Ke8 and Pd7, White to move | [`Certs.TwoPawn.solution`](Certs/TwoPawn.lean). A draw at every clock and after every history | 5,967 | 1,534 |
| Ke1 and Pd2 against Ke8 and Pe7, White to move | [`Certs.Adjacent.solution`](Certs/Adjacent.lean). A draw at every clock and after every history | 4,391 | 1,278 |
| Ke1, Pd2 and Pe2 against Ke8 and Pd7, White to move | [`Certs.ThreePawn.solution`](Certs/ThreePawn.lean). White wins at clock zero. `white_wins` covers every clock below 150 when the game starts there | 90,403 | 32,767 |
| Ke1, Pd2 and Pe2 against Ke8, Pd7 and Pe7, White to move | [`Certs.FourPawn.solution`](Certs/FourPawn.lean). A draw at every clock and after every history | 149,034 | 49,150 |

The last column counts the theorems that test entries. The boards of the
last three starts are [above](#searching-for-one-side-alone).

Each `solution` is a `SolutionFrom` with executable strategies. Its
axioms are `propext`, `Classical.choice` and `Quot.sound`, and the bounds
the strategies read use `propext` and `Quot.sound` alone.

| The corner draw | The one-pawn win | The two-pawn draw |
| --- | --- | --- |
| ![Black to move with king a8 against king e1 and pawn a4, at clock 0.](docs/boards/corner-draw.svg) | ![White to move with king e1 and pawn d2 against king e8, at clock 0.](docs/boards/start-d-pawn.svg) | ![White to move with king e1 and pawn d2 against king e8 and pawn d7, at clock 0.](docs/boards/pawn-duel.svg) |

Each start has occurred once. The draws hold after any other history
as well, because a bound of zero needs no claim by repetition. Each win
is stated for a game that starts at the position. The arrow on the left
marks `Kb8`, the move of the earlier [corner rule](PLAN.md#calibrate-the-checker-on-the-corner-defense).
The replayed certificate plays `Ka7` there. In the other two starts shown
the replayed strategies both begin with `Ke2`. Played against each other,
the two defenses of the two-pawn start reach bare kings after 20 plies.

**Keep each theorem small.** The kernel's time per entry grows with the
number of entries one theorem covers. On the corner draw it took 0.19 s
per entry with 10 entries in a theorem, 0.37 s with 40 and 1.56 s with
103. The exporter splits the tree into subtrees of about eight entries,
gives each its own theorem and joins them with `Tree.all_node`.

**Name every level of the tree.** Written as one term, the tree of the
three-pawn win took 1.5 MB. Lean stopped on it with a deep recursion in
its equality test, and with a larger stack it ran out of its step limit
after seven and a half minutes. The exporter now defines each join as a
small tree over two named subtrees and proves it with one application of
`Tree.all_node`.

**Keep each module small as well.** With its 32,767 definitions in one
module, the tree of the three-pawn win stopped Lean with the same deep
recursion. A module of that size for the four-pawn draw built, in 584
seconds. The exporter now writes the tree in blocks of at most 2,047
definitions, one module each. The data modules also set
`compiler.extract_closed false`. Lean's compiler spent 19 of 33 seconds
extracting closed terms from a part with 4,000 of those definitions, and
half a second of 11 with the option off.

**Check the theorems of a module one at a time.** Checked together, one
module of the win took as long and needed 4.7 GB in place of 0.8 GB.

One run on 24 threads replayed the first three in 5 minutes. The modules
took 5,744 seconds between them, about 2 entries per second on each
thread. The rate was 2.1 for the corner draw, 1.8 for the win and 2.4 for
the two-pawn draw. Each thread needs about 1 GB.

`lake build Certs` replays the four smallest, 16,199 entries. It took 9
minutes on 24 threads beside other searches. It leaves out the two
largest. `lake build Certs.ThreePawn` took 68 minutes, part of it beside
other searches. `lake build Certs.FourPawn` took 42 minutes with nothing
beside it, 59 entries per second over all 24 threads.

## Limits

- The solver stores each position in full. That fits three pieces and
  the 3.0 million positions of the two-pawn start, which took about
  7 GB. A full four-piece ending has up to 30 million placements and
  needs an index computed from the squares. Add a third pawn and play
  reaches five pieces with promoted pieces on both sides. The [searches
  for one side](#searching-for-one-side-alone) handle that start and the
  six-piece one, and each proves one side's claim only.
- The walk for one side lists every position it can reach, 9.6 million
  for the six-piece start. The search that keeps one move for the
  defender lists 1.0 to 1.5 million there. With the c-pawns added it
  [ran out of memory](#searching-for-one-side-alone) at 16 million.
- Memory is committed far beyond what is used in two cases. Sharing a
  large table with the worker threads committed 27 GB at once for 4.9
  million rows and more than 100 GB for 18.7 million, while under 4 GB
  was in use. Growing the tables of the search that keeps one move a
  step at a time committed 5.5 GB for a million positions, with 0.3 GB
  in use. The walk for one side keeps its table on one thread, and that
  search now sets its tables to the size of its limit at the start. The
  two-sided solver still shares its index.
- [Exact checker completeness](SolveChess/ExactComplete.lean) gives the
  converse for visible exact tables closed under legal moves, assuming
  a correct move generator. One-sided certificates may omit moves.
- Kernel checking is slow. One local run took 4.8 s for the 4 entries and
  8.9 s for the 28 with the reference conditions. The [replay](#replaying-a-certificate-in-the-kernel)
  checks 1 to 2.5 entries per second on each thread. The compiled check
  handles about 1,200 to 1,700 entries per second on each of 24 threads
  with the reference move generator and about 4,900 to 5,700 with
  `fastLegalMoves`.
- The replay covers a certificate for one start. A whole family of
  millions of positions is still checked by compiled code alone. The
  149,034 entries of the six-piece draw took 42 minutes on 24 threads.
- The tables assume the empty blocked set. They apply to games in which
  no stored position has yet occurred twice.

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

```sh
lake exe endings --from "4k3/3p4/8/8/8/8/3P4/4K3 w"
lake build Certs
```

The first command solves the two-pawn start in about six minutes and
needs about 7 GB. The second has the kernel replay the four smallest
certificates. Allow about 1 GB of memory for each core. To write the
certificates again, run the exports. A draw takes one run for each
defender.

```sh
lake exe endings P --start "k7/8/8/8/P7/8/8/4K3 b" --export Certs/Corner
lake exe endings P --start "4k3/8/8/8/8/8/3P4/4K3 w" --export Certs/DPawn
lake exe endings --from "4k3/3p4/8/8/8/8/3P4/4K3 w" --hold-for black --export Certs/TwoPawn
lake exe endings --from "4k3/3p4/8/8/8/8/3P4/4K3 w" --hold-for white --export Certs/TwoPawn
lake exe endings --from "4k3/4p3/8/8/8/8/3P4/4K3 w" --hold-for black --export Certs/Adjacent
lake exe endings --from "4k3/4p3/8/8/8/8/3P4/4K3 w" --hold-for white --export Certs/Adjacent
```

The two largest take longer to find and far longer to replay.

```sh
lake exe endings --from "4k3/3p4/8/8/8/8/3PP3/4K3 w" --win-for white --limit 60000000 --export Certs/ThreePawn
lake exe endings --from "4k3/3pp3/8/8/8/8/3PP3/4K3 w" --hold-for black --export Certs/FourPawn
lake exe endings --from "4k3/3pp3/8/8/8/8/3PP3/4K3 w" --hold-for white --export Certs/FourPawn
lake build Certs.ThreePawn
lake build Certs.FourPawn
```

The three-pawn search commits 13 GB. The two replays took 68 and 42
minutes on 24 threads.

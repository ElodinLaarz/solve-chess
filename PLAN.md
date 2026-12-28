# How we might solve chess

The [whole proof roadmap](ROADMAP.md) connects the opening to a playable
solution. This plan describes how to test the proposed methods and when
to change course.

**Start by proving that one side can stay safe.** A win for either side
settles the game. To prove a draw, give White and Black separate strategies
that each avoid losing against every legal response. The
[Lean rules](SolveChess/Solution.lean) already prove that perfect play has a
unique outcome. Finding that outcome and producing playable strategies
remain open.

The research question is whether a small collection of defensive rules
can connect forward search from the opening to verified endings. A rule
can cover many boards at once. A rule that covers only positions we can
already solve tells us little about that gap. Measure coverage where search stalls.

## How can we check a defense?

Fix a defender, a set of positions and an executable rule that picks a
move from the position. Compare positions by `positionKey`, which includes
the board, side to move, effective castling rights and legal en passant
opportunities. Check three conditions.

1. The defender is never checkmated in the set.
2. On the defender's turn, if any legal move exists, the chosen move must
   be legal. It must stay in the set or reach a proved dead position.
3. On the opponent's turn, **every** legal move satisfies the same
   condition on its destination.

[`ForcesAtLeastDraw.of_invariant`](SolveChess/Defense.lean) proves that these conditions imply
`ForcesAtLeastDraw` from **every** game state whose position belongs to
the set, for any halfmove clock and history. An automatic ending can only
be a draw or a win for the defender. Any valid opposing claim gives a
draw. Otherwise [`stateMeasure_lt_of_ongoing`](SolveChess/Termination.lean)
strictly decreases on every move, so even a repeating defense terminates.
The proof splits on whether play has ended. The strategy never has to
decide whether a position is dead.

[`Defense.check`](SolveChess/Defense.lean) checks a finite table. It requires
a row for the start and checks every row, including duplicates. A defender
row must give a legal move unless the defender is stalemated. An opponent
row lists no move. The checker gets all replies from
[`legalMoves`](SolveChess/Rules.lean). The only exit it recognizes outside
the table is [nonadjacent kings alone](SolveChess/BareKings.lean).
`Defense.sound` connects acceptance to the three conditions above.
[Tests](SolveChess/Examples.lean) corrupt a passing table to exercise
missing starts, illegal moves, checkmate against the defender, uncovered
replies and a bad duplicate.

### How do we find a table?

Start with candidate positions and ignore any suggested moves. In each
round, remove a defender position if it has no safe move unless the
defender is stalemated. Remove an opponent position if even one reply escapes.
Repeat until no position disappears, then choose one safe move per
defender turn that needs one.

[`Defense.search_valid` and `Defense.search_greatest`](SolveChess/DefenseSearch.lean)
prove that this procedure returns a valid table and keeps every position
that any valid table within the candidates can cover. This is a greatest
fixed point **relative to the candidates and the allowed exits**.
A removed position might have a defense outside the set or depend on a
draw claim. Its value remains unknown.

A table, a rule and a verified ending can now each lead into **their
union**. All three produce [clock bounds](BOUNDS.md#rules-beside-tables),
and the smaller of two valid upper bounds is valid.
[`Table.checkUpperWith`](SolveChess/BoundRules.lean) checks a table whose
entries rely on a rule or on another table. This lets a forward proof use
a backward result.

## Calibrate the checker on the corner defense

White has a king and one pawn on the a-file. Black's lone king is on a7,
a8 or b8. From a7 or b8 return to a8. From a8 choose b8 if legal,
otherwise a7, taking the pawn if present. Apply this rule only when a
legal move exists.

[The executable check](PlanChecks.lean) varies the pawn from a2 to a7,
tries every White king square and both turns, and excludes overlaps,
adjacent kings and check against the side that just moved. It counts each
placement and turn once.

| Check | Expected count |
| --- | ---: |
| Positions with White or Black to move | 926 + 984 = 1,910 |
| White moves checked for closure | 6,916 |
| Prescribed Black moves | 982 |
| Prescriptions that capture the pawn | 58 |
| Stalemates | 2 |

[`Corner.valid`](SolveChess/Corner.lean) proves closure using square
geometry. In particular, a pawn on a7 cannot advance. Black's king either
blocks a8 or would already be in check on b8 when it was White's turn.
Captures leave bare kings. With no rooks or black pawns, even an en
passant target left by a double push cannot change the available moves.
`Corner.non_losing` proves Black's guarantee for every admitted position,
clock and history. [`Corner.solution`](SolveChess/DrawExamples.lean) adds
White's guarantee and returns a complete draw for each of them.

Erase the moves and [the search](SolveChess/DefenseSearch.lean) recovers
all 1,910 positions. `Corner.search_non_losing` proves the resulting
strategy works even if it chooses different moves. The executable also
compares the stored rule with the enumeration above and times search
and verification separately. These timings measure compiled code.
For a comparison of proof sizes and kernel times, a second proof by
exhaustive enumeration remains to be built. Compare it with the geometric
proof, as in this [machine-checked rook ending](https://lmcs.episciences.org/5328/).

As a negative test, put White's king on d5, bishop on b6, pawn on a7 and
Black's king on a8. Black must play `Kb7`. This refutes the three-square
rule without settling the enlarged ending.

## When does history change the answer?

[The history reduction](HISTORY.md) proves which data suffice to recover
perfect-play value. At the opening the fixed set is empty. For other
starts, keep the keys seen at least twice and check root claims separately.
The recursive search never updates that set. The following tests exercise
positions where the incoming set matters.

### One board, three histories

Set White's king on c6, queen on h2 and Black's king on a7, White to move.
The FEN `8/k7/2K5/8/8/8/7Q/8 w - - 97 90` gives the clock but omits the
history. The executable check finds 27 legal first moves, no mate in one
and the following ways to force mate in two without allowing a claim.

| Incoming history at clock 97 | First moves that work |
| --- | --- |
| Only the current position key | `Qb2`, `Qc7+`, `Qh8` |
| Six-ply shuffle below | `Qb2`, `Qh8` |
| Two copies of one reply key per candidate, plus the current key | None |

For the shuffle, start with the queen on c7 and Black's king on a8 at
clock 91. Play `Qh2 Ka7 Qc7+ Ka8 Qh2 Ka7`. Now after `Qc7+`, Black can
declare `Ka8` for a third occurrence. The shuffle starts from an isolated
fixture. The last row deliberately constructs a raw history. Both are tests of
the rules. Neither asserts reachability from the standard opening.

The [compiled search](PlanChecks.lean) recovers a last winning clock of
97 for the first two histories. It finds a draw at 97 for the third.
[Lean also classifies a different queen ending](SolveChess/ClockExamples.lean)
for every history and clock.

[Two bound tables](BOUNDS.md#a-worked-example) now prove both sides of
the boundary for the 27-move fixture.

- **A reusable win.** [`BoundExamples.win`](SolveChess/BoundExamples.lean)
  proves `ForcesWin` at any clock up to 97 from four entries. It allows
  fewer than five occurrences of the root and at most one earlier
  occurrence of each key after `Qc7+`, `Qc7+ Ka8` and `Qc7+ Ka6`.
  The shuffle fails that precondition even though the board and clock agree.
- **Black's draw from 98.** `BoundExamples.hold` proves Black's defense
  for any history and any clock from 98 on. After each of White's 27
  first moves, Black declares a quiet king move that would reach 100
  under [FIDE Article 9.3.1](https://handbook.fide.com/chapter/E012023).
- **The draw at 98.** [`BoundExamples.drawFrom98`](SolveChess/DrawExamples.lean)
  adds White's guarantee and returns `SolutionFrom.draw`. Black has only
  a king, and [a lone king never wins](SolveChess/LoneKing.lean).

### What the checker proves

[`Table.checkLower` and `Table.checkUpper`](SolveChess/BoundTable.lean)
check a table of [clock bounds](BOUNDS.md) in one pass. An entry demands
a legal chosen move on our turn and every legal reply on theirs. Each
internal node needs at least one legal move, including opposing turns,
so a stalemate cannot pass vacuously. A winning entry leads to mate along
a path of strictly rising bounds, which rules out a dead position.
The entry respects the claim at 100 and the automatic draw at 150 and
gives mate precedence. For a defense a draw claim or a terminal draw suffices.

[`lower_sound` and `upper_sound`](SolveChess/Bounds.lean) connect an
accepted table to [`Frozen.wins`](SolveChess/Frozen.lean).
[`Frozen.test_iff`](SolveChess/FrozenPlay.lean) connects that search to
the full rules with both immediate and declared claims. At the root a
player may decline a claim. [`claimOrMate`](checks/Kernel.lean) illustrates
the difference. After `Qc7+ Ka8` from 98, White can claim immediately
or win with `Qb7#`.

The [compiled checks](PlanChecks.lean) reject the winning table when
`Ka6` is missing or a bound is one too high. The check returns only a
Boolean. Reporting the first failing entry and the reason remains to be
built. An unsupported case stays unknown.

### When can two lines share a proof?

[`stepState`](SolveChess/Game.lean) stores the whole ordered key history.
[`Frozen.value_congr`](SolveChess/ClockProfile.lean) gives sufficient
conditions for reusing an outcome. Equal position keys, clocks, fixed
sets and root repetition thresholds suffice. Within a fixed set,
[`one_byte`](SolveChess/ClockProfile.lean) covers all clocks. The byte
excludes the index, proof and strategy data.

1. **Bound the history.** For reachable states, a capture or pawn move
   strictly lowers `boardPotential` and no legal move increases it. Use
   the [termination argument](SolveChess/Termination.lean) to show
   that keys older than the most recent `halfMoveClock + 1` entries
   cannot recur. This needs a legal prefix, since arbitrary raw histories
   have no such guarantee.
2. **Check shared proofs locally.** Done for a fixed set.
   [Bound tables](BOUNDS.md) replace the two root searches per byte with
   lookups of the entries one move away. Local checks suffice even though
   the position graph has cycles, because a position and clock never
   repeat. Still to prove: every exact table passes the check, and one
   byte per key yields all four bounds.
3. **Measure reuse.** Compare a cache indexed by the full game state
   with one using the proved reduction on the same search. Count keys,
   bytes, cache hits, evaluation time and verification time. Use
   [`replay` and `replayFrom`](SolveChess/Game.lean) for real prefixes.

A capture or pawn move gives a natural entry point for checking an ending
at clock zero. [Syzygy's win/draw/loss probe](https://python-chess.readthedocs.io/en/stable/syzygy.html)
assumes such a reset and excludes castling rights. Use it to cross-check
candidates. Require a proof under our rules before closing a branch.

## How big a proof can we afford?

[Tromp estimates](https://github.com/tromp/ChessPositionRanking) about
4.8 × 10<sup>44</sup> legal positions. A weak solution can choose one
move on our turns and use rules to cover many opposing choices. We need
to measure how much this buys.

Keep the [kernel trust criteria](README.md#lean-4-formalization).
Compiled checks are useful for finding mistakes and testing candidates.
They do not certify a result. Inspect the axioms of both the executable
strategies and the proofs. Independently replay exported certificates.

One local Lean 4.29.1 run of [the benchmarks](checks/Kernel.lean) gave
these approximate times with one worker, excluding imports.

| Check | Seconds | Work per second |
| --- | ---: | ---: |
| Count White's 27 legal moves with `decide` | 2.24 | 0.45 positions |
| Same count with `decide +kernel` | 0.82 | 1.2 positions |
| Same count from `fastLegalMoves` with `decide +kernel` | 0.16 | 6.4 positions |
| Verify a declared claim after all 27 moves with `decide +kernel` | 3.70 | 7.3 replies |
| Check a [4-entry lower table](SolveChess/BoundExamples.lean) with `decide +kernel` | 4.78 | 0.84 entries |
| Check a 28-entry upper table with `decide +kernel` | 8.94 | 3.1 entries |

The fast count and the last two rows come from a second machine, where the reference
count takes 0.86 s. The table rows use `lake env lean -j1 --profile SolveChess/BoundExamples.lean`.
These are different workloads. Even at 7.3 replies per second, a billion
similar checks take over four core-years.

[`fastLegalMoves`](SolveChess/FastMoves.lean) lists only the squares each
piece can reach, tests king safety by looking outward from the king and
reads a board stored as eight records of eight squares. `mem_fastLegalMoves_iff` proves it
returns exactly the legal moves, for every raw position, and
`fastLegalMoves_perm` that it lists each once, in another order than
`legalMoves`. Compiled, it
counts the reference positions 17 to 53 times faster than `legalMoves`.
In the kernel the 27-move count drops from 0.86 s to 0.16 s. A
representation the kernel evaluates natively, such as bitboards over
`Nat`, remains to be tried. Report kernel-checked positions per
second separately from compiled throughput on every experiment.

**Proposed budget for a first design.** Target 100 checked entries per
second per core. At that rate, a billion entries take about 116 core-days.
At an assumed 64 bytes per entry, they occupy 64 GB before indexing.
Measure actual bytes, including indices and shared proofs. These are
proposed limits for comparing designs. The size of a chess solution is unknown.

**Measured so far.** The [compiled check of an exact table](BOUNDS.md#every-three-piece-ending)
handled 27,700 to 39,800 entries per second on 24 threads with the
reference move generator and 117,900 to 137,500 with `fastLegalMoves`,
or about 4,900 to 5,700 per thread. That meets the target for compiled code.
The kernel still checks 1 to 3 entries per second on the small tables
above. At that speed the queen ending alone would take one to four
core-days, and the kernel would also need an index it can evaluate.

**The kernel now replays extracted certificates.** [`Replay`](SolveChess/Replay.lean)
gives the kernel an index it can evaluate, a search tree over one number
per position. It checks about 2 entries per second on each thread,
provided each theorem covers only a few entries. The [first three certificates](BOUNDS.md#replaying-a-certificate-in-the-kernel)
hold 11,808 entries and replay in 5 minutes on 24 threads. The largest,
with 149,034 entries, takes 42 minutes. That is far below the proposed 100
entries per second. A certificate of a million entries would take about
six core-days. A whole family of millions of
positions is out of reach. The kernel gap now limits tables and no
longer limits small certificates.

## Which experiments could change the plan?

> The [region experiment](STRATEGY.md) uses its own limits and stopping
> rules. They supersede the growth test, the entry budget and the coverage
> thresholds below for that experiment. The measurements here stand.

1. **Solve smaller starts end to end.** On the standard board keep kings
   on e1 and e8, White to move, no rights, clock zero and one initial key.
   Start with White's d-pawn. Add Black's d-pawn, White's e-pawn, then
   Black's e-pawn, all on their starting ranks. [Test rules alongside
   tables](ROADMAP.md#which-milestones-would-change-our-odds) from the
   first start. Try the c-file next, then all eight pawns per side and
   a separate rook ending with only the kings and a rook per side on a1
   and a8. Keep ordinary moves and promotions. Use the same search,
   certificate and Lean check at every step. Record timeouts as unsolved.
   **Status.** [Every three-piece ending](BOUNDS.md#every-three-piece-ending)
   is solved and checked with this pipeline, including all promotions.
   The first start, with White's d-pawn alone, has a
   [checked certificate](BOUNDS.md#from-a-start-to-a-certificate).
   The second, with Black's d-pawn added, [is a draw](BOUNDS.md#a-pawn-on-each-side).
   The kernel has replayed both. The facing pawns cannot pass, so play
   from the second start reaches 2,996,852 positions and no four-piece
   ending with a promoted piece. `lake exe endings --from` solves just
   the positions a start can reach. With White's e-pawn added the pawns
   can capture and pass, and play reaches five-piece endings with
   promotions on both sides. That walk did not finish. [Searches for one
   side alone](BOUNDS.md#searching-for-one-side-alone) settle the next
   two starts all the same. The third is a win for White, from a search
   of 18,650,419 positions in which White gives up moves and positions.
   The fourth, with Black's e-pawn added, is a draw. Each of its defenses
   comes from a search of 9,577,550 positions in which the defender never
   promotes. The kernel has replayed the 90,403 entries of the win and
   the 149,034 of the draw. The c-file is not done. A search that keeps
   one move for the defender ran out of memory on it after listing 16
   million positions.
   Lookups, not move generation, now dominate the check.
2. **Measure growth.** For each completed start, record distinct reachable
   position keys `N`, entries `C` in the smallest verified certificate
   found, total bytes, peak memory, search time and verification time.
   Count both defenses for a draw. Keep counts from reduced graphs
   separate from legal game reachability. Estimate memory and checking
   time before each run. If either exceeds the chosen budget, test
   rules on the current size instead of waiting for more counts.
   As a screening heuristic, a power law `C = N^0.20`
   already gives about 860 million entries at Tromp's scale. If
   `log(C₂/C₁) / log(N₂/N₁)` exceeds 0.20 on two successive increases
   with exact counts, stop scaling the explicit tables and test symbolic
   rules. Treat this as a decision rule. Small starts cannot establish a
   scaling law for chess.
   **First measurements.** Two three-piece starts were measured with
   [`lake exe endings P --start`](BOUNDS.md#from-a-start-to-a-certificate).

   | Start | Result | N | C | log C / log N |
   | --- | --- | ---: | ---: | ---: |
   | Ke1 and Pd2 against Ke8, White to move | White wins below clock 92 | 818,905 | 5,658 | 0.63 |
   | Ke1 and Pa4 against Ka8, Black to move | Draw | 805,449 | 251 | 0.41 |
   | The same draw beside the lone-king rule | Draw | 805,449 | 183 | 0.38 |
   | Ke1 and Pd2 against Ke8 and Pd7, White to move | Draw | 1,735,234 | 589,287 | 0.92 |
   | The same draw beside the lone-king rule | Draw | 1,735,234 | 5,967 | 0.60 |
   | Ke1, Pd2 and Pe2 against Ke8 and Pd7, White to move | White wins below clock 150 | not counted | 90,403 | |
   | Ke1, Pd2 and Pe2 against Ke8, Pd7 and Pe7, White to move | Draw | not counted | 149,034 | |

   Each `N` counts keys reachable in the position graph, stopping at
   mate, stalemate, bare kings and a lone bishop or knight. It ignores
   the clock, repetition and other dead positions, so it is an upper
   bound on legal game reachability and not an exact game count.
   Each `C` is an upper bound on the smallest certificate, since none is
   known to be the smallest. In the one-pawn win and in the rows without
   the rule the holder plays the first accepted move. The rows beside
   the lone-king rule and the five- and six-piece rows use the [smaller
   certificates](BOUNDS.md#smaller-certificates), in which the holder
   prefers positions already listed and, where a rule applies, the
   positions it covers. In the one-pawn draw, White's defense is the lone-king rule and adds no
   entries. The two-pawn and six-piece draws count both defenses. Every
   ratio in the last column is far above 0.20.

   **The planned first step measures 0.07.** Step 1 keeps the kings and
   the turn and adds Black's d-pawn to White's. From that win to the
   two-pawn draw `N` grows 2.12 times and `C` grows from 5,658 to 5,967,
   so `log(C₂/C₁) / log(N₂/N₁)` is 0.07. That is below 0.20. Both `N` are
   counts in the position graph, which stand in for exact counts of
   legal game reachability, so this is a proxy for the rule's test. With
   the first accepted move and no rule the draw needs 589,287 entries
   and the figure is 6.2. The smaller certificates are what bring it
   down.

   **The rule has not been met.** It asks for two successive increases
   above 0.20 with exact counts. The second step needs an `N` for the
   five-piece start, and the five- and six-piece starts have none. Their
   proofs were found without listing what play can reach. Against the
   positions the one-sided searches list, the entries grow with
   exponents of 0.72 and 0.78. Those figures are not the rule's test
   either. The certificates themselves are 16 and 25 times larger than
   those of the starts two pawns below them.

   **A separate comparison of two draws measures 4.5.** The corner draw
   is a benchmark outside the planned starts, with Black to move and the
   pawn on a4. From it to the two-pawn draw, both beside the rule, `N`
   grows 2.15 times and `C` grows 32.6 times, so the figure is 4.5.
   Without the rule it is 10. The two starts differ in more than size.
   This comparison is not one of the rule's successive increases, and
   its `N` are graph counts as well. The [smaller certificates](BOUNDS.md#smaller-certificates)
   saved 99% of the entries, about 97% from the choice of move and the
   rest from the rule.
3. **Test coverage.** Freeze two samples before tuning rules. Use 100
   unsolved leaves from opening searches and 100 positions with 8-10
   pieces. Publish the legal prefixes, goals and baseline search limits.
   Try a perpetual check with several replies and a blocked pawn chain.
   Run with and without each rule on the same hardware and budget.
   Count newly certified goals in each sample. If fewer than five in
   each group close after both rules, stop expanding that collection
   and examine the uncovered positions.
4. **Compare searches.** Start with exhaustive short mates. Compare
   proof-number search, backward propagation from proved endings and
   engine-guided move ordering. Use engines only to choose what to try
   first. Track verified coverage, proof size and checking cost separately
   from search time. Retain the methods that improve these measurements
   under equal limits.
5. **Return to the opening.** Try to place the initial position in two
   verified safe sets, one per side. Publish the uncovered opponent
   replies. A forced win for either side also settles the question.

For methods, compare [checkers](https://cse.sc.edu/~mgv/csce580sp17/gradPres/schaeffer_CheckersIsSolved_Science2007.pdf)
and [Watkins on losing chess](https://magma.maths.usyd.edu.au/~watkins/LOSING_CHESS/ICGA2016.pdf)
for search with endgame databases, [Mhalla and Prost](https://arxiv.org/abs/1307.7118)
for a draw on a smaller board, and [Hurd](https://gilith.com/papers/chess.pdf)
for constructing endgame databases inside a theorem prover.

## Reproduce the checks

```sh
lake build --wfail
lake build planChecks --wfail
lake exe planChecks
lake build endings --wfail
lake exe endings Q
python3 checks/test_export.py
lake env lean -j1 --profile -DwarningAsError=true checks/Kernel.lean
lake env lean -DwarningAsError=true checks/Roadmap.lean
lake build Certs --wfail
```

[CI](.github/workflows/lean.yml) runs the proofs and compiled checks.
The compiled checks include both endgames, both [bound tables](BOUNDS.md) with three
corrupted copies, and 19 [reference perft counts](https://www.chessprogramming.org/Perft_Results)
across six positions. Perft counts legal move sequences while ignoring
draws. CI also solves and checks the queen ending with `lake exe endings Q`.
[`checks/test_export.py`](checks/test_export.py) checks that an export
leaves other files alone, fails when its search finds no certificate and
writes modules that build. A separate job has the kernel [replay the four
smallest certificates](BOUNDS.md#replaying-a-certificate-in-the-kernel).
Run `lake exe planChecks --deep` for the initial position through
depth five (4,865,609 leaves). The manual workflow also runs this test.

For an optional independent comparison, run
`uv run --no-project --with chess==1.11.2 python checks/compare.py`.
[The script](checks/compare.py) replays fixed lines and seeded random
games through `stepState`. It compares boards, turns, castling rights,
raw and effective en passant, clocks, repetition counts, immediate claim
thresholds, check, mate and stalemate. It does not decide dead positions.

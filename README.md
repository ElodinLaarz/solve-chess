# Solve Chess

**Can either side force a win from the standard starting position, or can
both sides avoid losing?**

Our goal is a [weak solution](https://webdocs.cs.ualberta.ca/~jonathan/publications/ai_publications/ijcai05checkers.pdf#page=1).
We want to prove the outcome under perfect play and give a strategy that a
player can follow from the first move. Proving the outcome alone would be an
*ultra-weak solution*. A *strong solution* would also give optimal play from
every legal position.

**[Read the roadmap for the whole proof.](ROADMAP.md)** The opening result
remains unknown. Lean proves we can split the search at every pawn move
or capture. A win needs one set of positions that the attacker can keep
reaching until mate. A draw needs two defenses that keep reaching safe
positions or end the game without losing. We can already play from
checked tables. Lean's kernel now [replays the certificates](#certificates-the-kernel-replays)
for six small starts, up to a draw with two pawns on each side. The
open problem is finding a compact proof that covers the opening and
every required reply.

**[The current experiment tries to defend many positions at once.](STRATEGY.md)**
It fixes the benchmark, the limits and what would count as progress.

The [history reduction](HISTORY.md) explains why the opening search can
use only the position and halfmove clock. The [research plan](PLAN.md)
describes experiments to test whether our methods can scale.

**[A proposed solution can be checked one position at a time.](BOUNDS.md)**
A table gives each position a bound on the last halfmove clock at which
a side still wins. Lean proves that a table passing a local check is
correct. The strategies play from the table without searching.

## What would prove each result?

| Result | What the proof must show |
| --- | --- |
| White wins | White can force checkmate no matter how Black plays. |
| Black wins | Black can force checkmate no matter how White plays. |
| Draw | Each side has a strategy that guarantees at least a draw against every legal response. |

Suppose White can guarantee at least a draw after `1. e4` against all 20 of
Black's replies and every subsequent move. That rules out a forced win for
Black. But what if White can win with `1. d4`? To prove a draw, we also need
to show that Black can avoid losing against all 20 of White's first moves
and every continuation White can choose.

## Which rules apply?

We use the [2023 FIDE Laws of Chess](https://handbook.fide.com/chapter/E012023)
for legal moves and game endings, with White to move and no prior moves.
We exclude clocks, resignations, agreed draws, and tournament procedures.

- Checkmate wins. Stalemate and dead positions end the game in a draw.
- The player to move may claim a draw by threefold repetition or the 50-move
  rule. A claim can also rely on a declared legal move that would satisfy the rule.
- Fivefold repetition and the 75-move rule end the game automatically in a
  draw. Checkmate on the last move takes precedence.

The proof must account for castling rights, legal en passant captures,
repetition history, and the count of moves since the last pawn move or capture.

## How can someone check the solution?

The solution must include the strategies needed for the result and an
independently verifiable proof. For each strategy, a reviewer must be able to
check that every prescribed move or draw claim is legal, every legal response
is covered, and every resulting game ends with the promised result or better.

A single line of play, an engine score, or an unbeaten record leaves open
what happens when the opponent plays something else.

## Lean 4 formalization

Lean proves that chess has a unique result under perfect play.
`exists_weakSolution`, `exists_strongSolution`, and
`exists_unique_gameValue` use `Classical.choice` and leave the opening
result unknown. `SolutionFrom`, `WeakSolution`, `UltraWeakSolution`, and
`StrongSolution` all admit noncomputable values.

**A weak solution must identify the result from `initialState`.** A win
needs an executable strategy and a `ForcesWin` proof for the winning
side. A draw needs an executable strategy and a `ForcesAtLeastDraw`
proof for each side. For a smaller example, `Examples.foolsSolution`
proves that Black wins with `Qh4#` after `1. f3 e5 2. g4`.

Check the executable data and the correctness proof separately.

1. Define each strategy with `def`. Reject `noncomputable` strategies
   and any strategy whose own `#print axioms` lists `Classical.choice`.
   Use `#guard` to exercise the outcome and the prescribed actions.
2. Have Lean's kernel check the proofs. Inspect `#print axioms` on the
   complete solution and reject `sorryAx`, custom axioms, and proofs
   that trust compiled code through tactics such as `native_decide`.
   The complete solution may use `Classical.choice` in erased proofs,
   which do not run when the strategy plays.

### Working with positions

Use `replay` with a proof of `LegalLine initialState moves` to reconstruct
the board, halfmove clock, and repetition history. The result includes
a `ReachableState` proof. Continue from it with `replayFrom`.

For test positions, build a board with `Board.empty.set` or wrap a
lookup function with `Board.mk`. Read a square with `board sq`.

A raw `GameState` can contain an illegal board, inconsistent castling or
en passant flags, or an arbitrary clock or history. For example, a board
can lack a king. A proof about such a state applies only under those
assumptions.

### Exact search with a fixed repetition set

[`Frozen.test_iff`](SolveChess/FrozenPlay.lean) proves that the reduced
search finds a win exactly when some strategy can force one under the
full rules. `Frozen.solve` returns a `SolutionFrom` with strategies, and
`Frozen.strong` implements `StrongSolution`. Both are executable. Exhaustive
search is still infeasible from the opening.

For each fixed repetition set, [one byte](SolveChess/ClockProfile.lean)
per position key encodes the outcome across all halfmove clocks. The
decoder also checks the current key's repetition count. For example,
in [this queen ending](HISTORY.md#a-position-where-the-past-matters),
Black has only `Ka7`. With a fresh history, the byte is 249. White wins
through halfmove 98, then Black can draw.

```lean
import SolveChess
open SolveChess

#guard Frozen.probe (fun _ => false) Examples.claimState.position 98 == 249
#guard Frozen.decode 249 .black 98 1 == some .whiteWins
#guard Frozen.decode 249 .black 99 1 == some .draw
#guard Frozen.decode 249 .black 98 3 == some .draw
#guard Frozen.decode 255 .black 98 1 == none
```

Use `Frozen.encode` for an unknown position. Here `Frozen.probe` tries
clock 98 first because we expect a short win. Both produce the same
[clock profile](HISTORY.md#one-byte-for-all-clocks).

### Bound tables

[`Table.checkLower` and `Table.checkUpper`](SolveChess/BoundTable.lean)
compare each stored bound with the bounds one move away. They also
require the index to find every stored entry, so an accepted table
proves each bound it stores.
[`lower_sound` and `upper_sound`](SolveChess/Bounds.lean) prove that an
accepted table agrees with `Frozen.wins`. A lower bound certifies a win
and an upper bound certifies a defense. [`Bounds.attack` and `Bounds.defend`](SolveChess/BoundPlay.lean)
play from the table with one pass over the legal moves per turn.

For example, put White's king on c6 and queen on h2 and Black's king
on a7, White to move. [Four entries](BOUNDS.md#a-worked-example) prove
a win through halfmove 97.

```lean
import SolveChess
open SolveChess SolveChess.Bounds SolveChess.BoundExamples SolveChess.Square

#guard winTable.checkLower (fun _ => false) .white
#guard winTable.lower root == 98
#guard attack (fun _ => false) .white winTable.lower ⟨root, 97, [positionKey root]⟩ ==
  .move ⟨h2, c7, none⟩

example : ForcesWin .white (attack (fun _ => false) .white winTable.lower)
    ⟨root, 97, [positionKey root]⟩ :=
  attack_wins_fresh (Table.lower_ok winTable_ok) winTable.lower_respects (by decide +kernel)
```

`BoundExamples.win` allows other histories, and `BoundExamples.hold`
proves Black's draw from halfmove 98 after any history. Both results
concern one side. [`BoundExamples.drawFrom98`](SolveChess/DrawExamples.lean) adds
White's guarantee from the [lone-king rule](BOUNDS.md#rules-beside-tables) and
returns a complete draw.

`lake exe endings P` solves the pawn ending with every promotion and
checks all 1,953,019 positions with [`Table.exactEntryOk`](SolveChess/Exact.lean).
`lake exe endings --from "4k3/3p4/8/8/8/8/3P4/4K3 w"` solves the
2,996,852 positions play can reach from a start with a pawn on each side.
Add `--win-for white` or `--hold-for black` to [search for one side's
proof alone](BOUNDS.md#searching-for-one-side-alone), which reaches
starts the full walk cannot list.
[Every three-piece ending](BOUNDS.md#every-three-piece-ending) passes,
with castling rights included. `Table.exact_ok` proves that an accepted
table gives the exact last winning clock. `Table.solveLone` turns a
stored position into a complete solution when Black has only a king,
the position is not checkmate and the game starts there. The run itself
is compiled code, so it tests the tables without certifying them.

### Certificates the kernel replays

`lake exe endings --export` writes the certificate for one start as Lean
modules. [`Replay`](SolveChess/Replay.lean) stores each position as one
number in a search tree of bounds and proves that a tree whose entries
all pass gives valid bounds everywhere. The kernel checks every entry.
No compiled check is trusted.

| Start | Result | Entries |
| --- | --- | ---: |
| Ke1 and Pa4 against Ka8, Black to move | [Draw](Certs/Corner.lean) at every clock and after every history | 183 |
| Ke1 and Pd2 against Ke8, White to move | [White wins](Certs/DPawn.lean) at clock zero | 5,658 |
| Ke1 and Pd2 against Ke8 and Pd7, White to move | [Draw](Certs/TwoPawn.lean) at every clock and after every history | 5,967 |
| Ke1 and Pd2 against Ke8 and Pe7, White to move | [Draw](Certs/Adjacent.lean) at every clock and after every history | 4,391 |
| Ke1, Pd2 and Pe2 against Ke8 and Pd7, White to move | [White wins](Certs/ThreePawn.lean) at clock zero | 90,403 |
| Ke1, Pd2 and Pe2 against Ke8, Pd7 and Pe7, White to move | [Draw](Certs/FourPawn.lean) at every clock and after every history | 149,034 |

```lean
import Certs.TwoPawn
open SolveChess Certs.TwoPawn

example (clock : Nat) (history : List PositionKey) :
    (solution clock history).outcome = .draw := rfl
```

From the third start on both sides can promote, so [neither guarantee](BOUNDS.md#a-pawn-on-each-side)
comes from the lone-king rule alone. In the last three the pawns can
capture and pass each other. Their certificates come from [searches for
one side's proof alone](BOUNDS.md#searching-for-one-side-alone). These
are specified starts. Nothing here says the ordinary opening can reach
them.

Run `lake build Certs` to replay the first four. It takes under 10
minutes on 24 threads and about 1 GB for each thread.
`lake build Certs.ThreePawn` took 68 minutes and
`lake build Certs.FourPawn` took 42.

### Defensive certificates

A defense table gives one move on each live defender turn and covers every
legal reply on the opponent's turn. [`Defense.check`](SolveChess/Defense.lean)
checks the starting position and every row. `Defense.sound` proves that
the resulting strategy guarantees at least a draw, for any halfmove
clock and repetition history.

For example, put White's king on e1, White's pawn on a4 and Black's
king on a8. Black plays `Kb8`. Lean checks the continuation against every
legal White response.

```lean
import SolveChess
open SolveChess SolveChess.Square

#guard Corner.defend ⟨Corner.position e1 a8 a4 .black, 0, []⟩ == .move ⟨a8, b8, none⟩

example (clock : Nat) (past : List PositionKey) :
    ForcesAtLeastDraw .black Corner.defend ⟨Corner.position e1 a8 a4 .black, clock, past⟩ :=
  Corner.non_losing ⟨e1, a8, a4, rfl, by change Corner.Admissible e1 a8 a4 .black; decide⟩
```

[`Corner.non_losing`](SolveChess/Corner.lean) covers either turn, every
admissible White king square, a pawn on a2 through a7 and Black's king
on a7, a8 or b8. [`Defense.search`](SolveChess/DefenseSearch.lean) also
finds a defense from just those positions. `Corner.search_non_losing`
proves its guarantee. Both results concern Black alone.
[`Corner.solution`](SolveChess/DrawExamples.lean) adds a strategy for White and returns a
complete draw for every position in the family.

### Modules

| Module | What it covers |
| --- | --- |
| [Basic](SolveChess/Basic.lean) | Board, pieces, moves, castling rights, and initial position |
| [Rules](SolveChess/Rules.lean) | Legal moves, proofs that each occurs exactly once, checkmate, stalemate, dead positions, and repetition identity |
| [Game](SolveChess/Game.lean) | Game state, move history, automatic endings, draw claims, and certified replay |
| [Termination](SolveChess/Termination.lean) | Proof that every legal move in an ongoing game strictly decreases `stateMeasure`, so every game ends |
| [Solution](SolveChess/Solution.lean) | Strategies, guarantees, solution types, uniqueness of the outcome, and determinacy |
| [BareKings](SolveChess/BareKings.lean) | Proof that nonadjacent kings alone form a dead position |
| [Defense](SolveChess/Defense.lean) | Finite defense tables, executable strategy and soundness proof |
| [DefenseSearch](SolveChess/DefenseSearch.lean) | Greatest fixed point within a finite set of candidate positions |
| [Corner](SolveChess/Corner.lean) | Proofs for the prescribed and automatically generated corner defenses |
| [Frozen](SolveChess/Frozen.lean) | Reference search and strategies with a fixed repetition set |
| [FrozenPlay](SolveChess/FrozenPlay.lean) | Soundness, completeness, strategy translations and executable solver |
| [Phase](SolveChess/Phase.lean) | Necessary and sufficient conditions for a win or defense using phases of at most 100 plies |
| [PhaseBounds](SolveChess/PhaseBounds.lean) | Construction of phase covers from local bounds and finite defense checks |
| [Roadmap](SolveChess/Roadmap.lean) | First-move obligations for each outcome and the length bound on reduced search paths |
| [ClockProfile](SolveChess/ClockProfile.lean) | Clock monotonicity, one-byte encoding and boundary verification |
| [ClockExamples](SolveChess/ClockExamples.lean) | One queen ending classified for all clocks and histories |
| [Bounds](SolveChess/Bounds.lean) | Lower and upper bounds on the last winning clock, with local conditions and soundness |
| [BoundPlay](SolveChess/BoundPlay.lean) | Strategies that play from bounds, with proofs of a win and of a defense |
| [BoundTable](SolveChess/BoundTable.lean) | Finite tables with an untrusted index and a one-pass check |
| [BoundExamples](SolveChess/BoundExamples.lean) | A queen ending certified on both sides of its clock boundary |
| [LoneKing](SolveChess/LoneKing.lean) | Proof that a side with only a king never wins |
| [BoundRules](SolveChess/BoundRules.lean) | Combining rules with tables, and defense tables as upper bounds |
| [DrawExamples](SolveChess/DrawExamples.lean) | Complete draws for the queen ending and the corner defense |
| [Exact](SolveChess/Exact.lean) | One-pass check of exact tables, exactness of each stored number and solutions from a table |
| [TableIndex](SolveChess/TableIndex.lean) | A hash index for tables that needs no proof |
| [FastMoves](SolveChess/FastMoves.lean) | A faster legal move generator proved to list the reference moves once each, in another order |
| [Replay](SolveChess/Replay.lean) | Certificates as search trees of position codes, with entry checks the kernel can run and their soundness |
| [ReplayExamples](SolveChess/ReplayExamples.lean) | The queen ending replayed from trees, and four damaged trees that are rejected |
| [Cells](SolveChess/Cells.lean) | One test for a background of pieces and every placement of the kings |
| [Cells.Bits](SolveChess/Cells/Bits.lean), [Board](SolveChess/Cells/Board.lean), [Moves](SolveChess/Cells/Moves.lean) | Sets of king placements as numbers, with king steps, checks and legal moves |
| [Cells.Sound](SolveChess/Cells/Sound.lean) | Proof that accepted cells give a playable defense |
| [Regions.Quick](SolveChess/Regions/Quick.lean) | A faster test for explicit defenses, as a control |
| [Regions.Input](SolveChess/Regions/Input.lean) | Benchmark positions certified with their exact histories |
| [Regions.Credit](SolveChess/Regions/Credit.lean) | The guarantee a scored White defense must prove |
| [Examples](SolveChess/Examples.lean) | Verified mate and draw strategies, move counts, castling, en passant, promotions, stalemate, dead positions, and draw rules |

Run the proofs and examples with the pinned Lean toolchain. The project
has no external Lean dependencies.

```sh
lake build --wfail
```

The [research checks](PLAN.md#reproduce-the-checks) include the safety
theorem, move counts and an optional comparison against python-chess.

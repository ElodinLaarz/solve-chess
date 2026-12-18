# How we might solve chess

**Prove a win and a draw on the same board.** Changing the halfmove
clock from 97 to 98 gives the defender a draw claim. Use these two Lean
proofs to build a checker for strategies found by search. Then test whether
one defensive rule can replace thousands of separate proofs.

[John Tromp estimates](https://github.com/tromp/ChessPositionRanking) about
4.8 × 10<sup>44</sup> legal chess positions. Even one bit per position
would take about 6 × 10<sup>43</sup> bytes. The size of a
[weak solution](README.md) is a different question. On our turn we can
choose one move. On the opponent's turn we must cover every legal response,
but one argument can cover many responses at once.

The [Lean formalization](SolveChess/Solution.lean) already proves that
perfect play has a unique outcome. It leaves the opening result unknown.
Our research question is whether forward search from the opening and
backward search from endgames can meet through proofs that cover whole
families of middlegame positions.

## What should the next PR prove?

Add two executable `SolutionFrom` examples to the
[Lean tests](SolveChess/Examples.lean). Use `foolsSolution` and
`claimSolution` as models for a win and a draw. The new examples must handle
two different mating moves and a defense against every first move.

White has a king on c6 and a queen on h2. Black's king is on a7.
Use a [`GameState`](SolveChess/Game.lean) with history
`[positionKey position]` for each test. FEN supplies the halfmove clock
but omits prior repetitions. These are isolated test states with no
claim of reachability from the opening.

| Starting state (FEN) | Required proof |
| --- | --- |
| `8/k7/2K5/8/8/8/7Q/8 w - - 97 90` | White wins with `ForcesWin` |
| `8/k7/2K5/8/8/8/7Q/8 w - - 98 90` | Draw with `ForcesAtLeastDraw` for each side |

**At 97**, White plays `Qc7+`. Black has exactly two replies. Answer
`Ka8` with `Qb7#` and `Ka6` with `Qb6#`. Black's move would bring the
clock to 99, too early to claim. White chooses mate on halfmove 100.

**At 98**, after each of White's 27 legal moves, Black has a legal
non-capturing king move that would bring the clock to 100. In an ongoing
game Black can declare that move and claim a draw without playing it
([FIDE Article 9.3.1](https://handbook.fide.com/chapter/E012023)).
For White's half of the proof, reuse `Qc7+`. Accept a draw if Black
claims and give mate after either king move if Black plays on.

Have Black scan `legalMoves` for the first move that satisfies
`CanClaimDrawAfter`. Check both outcomes and the strategies' actions
with `#guard`. Inspect `#print axioms` for each strategy and each solution
under the [trust criteria](README.md#lean-4-formalization).
Run `lake build --wfail` without an engine or endgame database.

## How should the checker work?

Turn the repeated steps in those proofs into a Lean checker. Start with
king and queen against king. Give it a state, an executable `Strategy`,
a goal (win or avoid losing), and a finite tree of moves and claims.
Prove once that acceptance implies `Guarantees` for **that strategy**
from **that state**. Search can then propose trees without becoming part
of the trusted proof.

1. **At a terminal state**, prove `AutomaticOutcome` and check the goal.
   To continue, establish `Ongoing`. A legal move alone cannot rule out a
   dead position. Use `Ongoing.of_legalMove` with a continuation where
   mate remains possible and check both automatic draw limits. Leave
   unresolved endings unknown.
2. **On our turn**, evaluate the strategy. Check that the tree agrees
   with its action, that the action is legal, and that a claim satisfies
   the goal. For a move, continue from `stepState`.
3. **On their turn**, cover every move in [`legalMoves`](SolveChess/Rules.lean).
   Use `mem_legalMoves_iff` for completeness and `nodup_legalMoves` for
   uniqueness. Test `CanClaimDrawNow` at the current state and
   `CanClaimDrawAfter` for every legal move. A valid claim refutes a
   forced win.

The checker should accept White's win at 97 and both non-losing strategies
at 98. Test the winning tree again with the `Ka6` branch missing, an
illegal move substituted, or the clock changed to 98. Report the first
failing line and why it fails. At 98 the checker should identify Black's
draw claim even though both mating lines still work on the board.

## Which approaches should we pursue?

Use exhaustive search on short mates as a baseline. Measure the cost of
finding a proof separately from its size and the time to check it.

| Approach | First experiment | Why it might help |
| --- | --- | --- |
| Forward search | Compare exhaustive search on short mates with proof-number search, which estimates the work to prove or refute a claim. | Focus on branches most likely to settle the result. |
| Backward search | Start with mates and draws. Propagate results to their predecessors, recording a move and a bound on the steps to mate for wins. | Many branches can reuse a checked ending. |
| Rules for families of positions | Check the corner defense below, then add a bishop. | One strategy can cover positions even when their boards differ. |
| Engine or learned move ordering | Compare an engine's suggestions with a fixed move order. | Find shorter proofs or earlier refutations. An evaluation alone cannot close a branch. |

The [checkers solution](https://cse.sc.edu/~mgv/csce580sp17/gradPres/schaeffer_CheckersIsSolved_Science2007.pdf)
combined forward search with endgame databases. For chess, use
[Syzygy](https://python-chess.readthedocs.io/en/stable/syzygy.html) as a
cross-check where its assumptions match. Its win/draw/loss probe assumes a
reset halfmove counter and excludes castling rights. The two endgames
above show why a lookup alone cannot settle an arbitrary game history.

## Can one rule replace thousands of branches?

Try proving `ForcesAtLeastDraw` for Black with a lone king against
White's king and a pawn on the a-file. Start with Black's king on a7,
a8, or b8. On Black's turns in an ongoing game, follow this rule.

1. From a7 or b8, return to a8.
2. From a8, play to b8 if legal. Otherwise move to a7, capturing the pawn
   if it is there.

Prove that Black cannot be checkmated in this set, every legal White move
stays in it, and Black's prescribed move is legal and stays in the set or
leaves bare kings. The pawn cannot promote. If it is on a7 and Black's
king is on b8, it gives check, so it must be Black's turn.

To reproduce the baseline, put the pawn on a2 through a7, vary White's
king over the board, and try both sides to move. Exclude overlaps,
adjacent kings and positions where the side that just moved is in check.
Count each board and side to move once. Ignore the clock and history
when enumerating moves.

| Check | Expected count |
| --- | ---: |
| Positions | 1,910 |
| Legal White moves | 6,916 |
| Prescribed Black moves | 982 |
| Black moves that capture the pawn | 58 |
| Stalemates | 2 |

The 58 captures leave bare kings. Generalize `kingVsKing_is_deadPosition`
from its single example to arbitrary legal placements of the two kings.

Use the invariant argument in `IsLegalStrategy.of_local` as a model.
Legality alone leaves the outcome open. Prove the non-losing guarantee
by induction using [`stateMeasure_lt_of_ongoing`](SolveChess/Termination.lean).
Every draw satisfies the goal, so the defense works across different
clocks and histories. A forced win must also rule out opposing claims.

## How do we get from here to the opening?

1. **Find where a rule breaks.** Give White a bishop that cannot attack a8.
   With White's king on d5, bishop on b6, pawn on a7, and Black's king on
   a8, Black's only legal move is `Kb7`. The three-square defense fails.
   Refine the set and strategy, then search again for a counterexample.
2. **Check a rule without listing every board.** A short rule still costs
   too much if checking it requires visiting every position. Express the
   three checks above in Lean and prove them from square geometry.
   Compare proof size and checking time against enumeration. See this
   [machine-checked rook endgame strategy](https://lmcs.episciences.org/5328/).
3. **Check games from the opening.** Use `replay` and `replayFrom` with
   certified legal lines. Test the checker on the existing special moves,
   repetition and draw examples. Share a proof for identical game states
   or prove that the differences do not matter. Equal `PositionKey` values
   give the same legal moves and successor positions, but the two queen
   endings show why they cannot identify a solved game state.
4. **Measure the gap.** Compare explicit trees, shared proofs of identical
   states, and rules covering whole sets. Start with forced tactics, then
   quiet positions with more pieces. Use the same held-out positions,
   hardware, time limits, and memory limits. Publish verified results,
   unsolved cases, search time, proof size, and checking time. Keep a
   technique if it settles more cases within budget or reduces the cost
   of the same proofs. If quiet positions still overwhelm search, look
   for broader defensive rules before adding machines.
5. **Work from the starting position.** Test whether White can avoid losing
   with one opening against every reply. Separately seek a defense for
   Black against all 20 first moves. For each uncovered reply, try to reach
   a checked ending or prove a rule that covers it. Publish the remaining
   replies alongside the verified branches. Two complete defenses or one
   verified forced win settle the game. Failure to find a defense leaves
   the question open.

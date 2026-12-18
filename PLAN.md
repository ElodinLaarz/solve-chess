# How we might solve chess

**Build a strategy checker first.** Use it to test a combination of forward
search from the opening, backward search from endgames, and rules that
cover whole families of positions. The biggest unknown is whether those
rules can cover enough of the middlegame to connect the two searches.

[John Tromp estimates](https://github.com/tromp/ChessPositionRanking) about
4.8 × 10<sup>44</sup> legal chess positions. Even one bit per position
would take about 6 × 10<sup>43</sup> bytes. The size of a
[weak solution](README.md) is a different question. On our turn we can
choose one move. On the opponent's turn we must cover every legal response,
but one argument can cover many responses at once.

## What should the next PR prove?

Build a small checker for king and queen against king, including captures
that leave bare kings. Give it a starting state, a side, a goal (win or
avoid losing), and a hand-written tree of moves and draw claims. The checker
generates the legal choices itself, checks our chosen action, and requires
proof for every opposing action. Each branch must end in a result that
meets the goal. Reject incomplete trees and unsupported positions.

Use these two test inputs. White has a king on c6 and a queen on h2. Black's
king is on a7. White moves first. For these isolated tests, assume none
of the positions in the proof occurred earlier in the game. The only
difference is the number of halfmoves since the last pawn move or capture.

| Starting state (FEN) | Expected result |
| --- | --- |
| `8/k7/2K5/8/8/8/7Q/8 w - - 97 90` | White wins |
| `8/k7/2K5/8/8/8/7Q/8 w - - 98 90` | Draw |

**At 97**, White plays `Qc7+`. Black has exactly two replies. After `Ka8`,
White plays `Qb7#`. After `Ka6`, White plays `Qb6#`. White delivers mate on
halfmove 100. The 50-move draw requires a claim.

**At 98**, Black can claim a draw after *each of White's 27 legal moves*
by declaring a legal non-capturing king move that would reach halfmove 100
([FIDE Article 9.3.1](https://handbook.fide.com/chapter/E012023)).
White can still play `Qc7+` and mate if Black declines to claim. Together
these strategies prove a draw.

The checker passes if it accepts the win and both defenses for the draw,
then rejects the win when we delete the `Ka6` branch, supply an illegal
move, or change 97 to 98. It should report the first failing line and the
reason. Run these tests without an engine or endgame database.

The [Lean 4 formalization proposed in PR #2](https://github.com/ElodinLaarz/solve-chess/pull/2)
gives us a way to check the checker. If we adopt it, prove that every
accepted tree yields a strategy satisfying `Guarantees` for the stated
goal. Combine the two defenses into a `SolutionFrom` for the drawn test.
The existence theorem `exists_weakSolution` leaves the actual result from
the opening to be determined.

## Which approaches should we pursue?

After the checker, build a simple search to generate proofs as a baseline.
Put the first research effort into the corner defense below. It tests
whether we can shrink the proof itself. Try better move ordering once we
can measure how much time we spend finding proofs.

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
reset halfmove counter and excludes castling rights. The two tests above
show why a lookup alone cannot settle an arbitrary game history.

## Can one rule replace thousands of branches?

Try proving that Black can avoid losing with a lone king against White's
king and a pawn on the a-file. Start with Black's king on a7, a8, or b8.
Whenever the game is still live and Black must move, follow this rule.

1. From a7 or b8, return to a8.
2. From a8, play to b8 if legal. Otherwise move to a7, capturing the pawn
   if it is there.

The proof has three checks. Black is never checkmated in this set. Every
legal White move stays in the set. Black's prescribed move is legal and
stays in the set or leaves bare kings. In particular, the pawn cannot
promote. If the pawn is on a7 and Black's king is on b8, the pawn gives
check, so it must be Black's turn.

To reproduce the test, place the pawn on a2 through a7, vary White's king
over the board, and try both sides to move. Exclude overlaps, adjacent
kings, and positions where the side that just moved is in check. Expect
1,910 cases, with 6,916 White moves to check, 982 prescribed Black moves,
and two stalemates.

This argument can ignore earlier draw opportunities because every draw
helps the defense. Only finitely many pawn moves and captures are possible,
so the automatic 75-move rule eventually ends any remaining play. A winning
strategy needs a separate proof of progress to mate before a defender can
claim a draw.

## How do we get from here to the opening?

1. **Find where a rule breaks.** Give White a bishop that cannot attack a8.
   With White's king on d5, bishop on b6, pawn on a7, and Black's king on
   a8, Black's only legal move is `Kb7`. The three-square defense fails.
   Refine the set and strategy, then search again for a counterexample.
2. **Check a rule without listing every board.** A short rule still costs
   too much if checking it requires visiting every position. Express the
   three checks above as logical statements. Try a theorem prover to show
   that no placement or legal move can violate them, starting with the
   corner defense. Compare against enumeration on the same set. Require
   a proof others can check, as in this [machine-checked rook endgame strategy](https://lmcs.episciences.org/5328/).
3. **Extend the checker to standard chess.** Replay move histories. Test
   castling, en passant, all promotions, dead positions, repetition, and
   claimed and automatic draws. Share a proof only when all relevant rights,
   counters, and history match, or when a checked argument covers the
   differences. Treat unresolved cases as unknown.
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

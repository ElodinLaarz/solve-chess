# How much history does perfect play need?

**For a search starting from any game state, freeze the set of position
keys that have appeared at least twice. Never update it during search.**
Lean proves this preserves the perfect-play value under the
[project's rules](README.md#which-rules-apply). The search also produces
strategies for the original game, including both kinds of draw claim.

At the standard opening the set is empty. The win test there takes just
the position and a halfmove clock starting at zero. This removes a
dimension from the search. The opening outcome remains unknown.

## How much of a reachable history can matter?

**Keep the current key and one previous key per ply on the halfmove
clock.** This includes the position just after the last pawn move or
capture, or the starting position if neither has happened. For a
reachable game still in progress, that is at most 150 keys. The
automatic draw rule bounds the clock by 149 while play continues.
We can then apply the twice-seen test to this shorter history.

The [proof](SolveChess/Contact/Window.lean) preserves every outcome a
player can guarantee, including with strategies that read the whole
history. Fix the cutoff at the start of the query. A player written
for the longer history can have the discarded keys supplied again.
A player written for the shorter one can ignore exactly that many
old keys on each later turn. Both see all moves since the query.

## What can be forgotten after a capture?

After a capture **or a pawn move**, start with the resulting position,
clock zero and its key recorded once. [Lean proves](SolveChess/Contact/Fresh.lean)
that all future claims and automatic results agree with the original
game. Count one for each piece and add the number of ranks each pawn
still has to travel to promote. This [sum](SolveChess/Termination.lean)
never increases. Every capture or pawn move strictly decreases it,
including promotion and en passant. No key from before that move can
ever recur.

The [opening defense](SolveChess/Contact/Criterion.lean) uses this fact
to compare continuations at different move numbers. A strategy that
depends on history can be given just the keys since the change of policy.
In the other direction, a strategy written for the original game can
have its earlier keys supplied again. The same reasoning lets a
[mating plan](checks/branches.md) keep its deadline across different
histories when its first move resets the clock.

## A position where the past matters

Put White's king on c6 and queen on b5, Black's king on a8, Black to
move. Black has only `Ka7`. White can reply `Qb7#`.

[Lean proves](SolveChess/ClockExamples.lean) that White wins exactly
when all three conditions hold.

1. The halfmove clock is at most 98.
2. The current position has occurred fewer than three times.
3. The position after `Ka7` has occurred fewer than twice so far.

Every other input gives a draw. At clock 98 Black's move reaches 99 and
White can mate on 100. At clock 99 Black can **declare** `Ka7` and claim
the draw. Two earlier occurrences of the destination allow the same claim
even at clock zero. No other earlier position matters in this example.

## The general reduction

Let `p` be the starting position, `k` the clock and `H` the history,
including the current key. A [position key](SolveChess/Rules.lean) records
the board, turn, effective castling rights and legal en passant opportunity.
Define the fixed set

$$
B = \{x : \operatorname{count}_H(x) \ge 2\}.
$$

For each side, [`Frozen.test`](SolveChess/Frozen.lean) checks the root's
repetition count. It delegates the clock checks and recursive search to
`Frozen.wins`. On the attacking side's turn one winning move suffices. On the
opponent's turn at least one legal move must exist and every legal reply
must preserve the win. Checkmate takes precedence. There are two different
places to handle claims.

- **At the root**, the player to move can decline a claim and win.
  An immediate claim rules out a forced win for the other side. Five
  occurrences or 150 plies end play automatically unless already mated.
- **After a move**, a destination in `B` or a clock of at least 100
  rules out a forced win unless the move delivers mate. The defending
  player can claim by declaring the move or on arrival, depending on
  who is moving.

The recursive call keeps `B` unchanged, even after visiting a key that
occurred once in the input. The history-free recursion terminates by
[`stateMeasure`](SolveChess/Termination.lean). At every winning node
there is a legal path to mate, so the node cannot be dead. This avoids
a general dead-position oracle.

### Why no newly created claim can spoil a win

A winning move chosen at the current clock might allow a repetition.
Instead, for each winning position choose a move that wins at its
**latest winning clock** $L(p)$. The actual clock can be smaller.
[Clock monotonicity](SolveChess/ClockProfile.lean) says that starting
earlier or removing blocked keys preserves a win.

For a fixed side and set, give the position the rank

$$
R(p) = 151\,\operatorname{boardPotential}(p) + 150 - L(p).
$$

A pawn move or capture lowers board potential. On any other continuing
move the next latest winning clock is at least $L(p)+1$. In both cases
rank strictly decreases, including on every legal opponent reply.
Equal position keys have equal rank.

Consider an unblocked key of lower rank. It occurred at most once before
the search, and it cannot have occurred on the winning path so far.
The next visit gives at most two occurrences. This is the invariant
in [`advance` and `attack_wins`](SolveChess/FrozenPlay.lean). A mating
move ends the game directly.

### Why a failed search really gives a defense

A failed test supplies an escaping reply on the defender's turn and
rules out a winning continuation after every attacking move. Any key
in the fixed set still has at least two earlier occurrences on arrival.
The defense can therefore turn each relevant boundary into a legal
claim. The strictly decreasing game measure distinguishes the input
from later arrivals, so a key seen exactly twice at the start never
causes a premature claim. Automatic endings require no action.

[`test_iff`](SolveChess/FrozenPlay.lean) combines the two strategies
with head-to-head soundness. It quantifies over **all** opposing
strategies, including those inspecting the full history. For any fixed
input, `positional_win` shows that one can play a win by reading only
the position. `positional_defense` shows that position and clock suffice
for a non-losing strategy. The choice of strategy can depend on the input.

## One byte for all clocks

Fix `B` and a position key. Either side's winning clocks form an initial
interval, and the sides cannot both win at clock zero. So the winner
cannot switch from one side to the other as the clock increases.
[`one_byte`](SolveChess/ClockProfile.lean) proves that the following
encoding works for every clock and every history inducing `B`.

| Byte | Meaning before the root repetition checks |
| ---: | --- |
| 0 | Draw at every clock |
| 1-99 | Player to move wins through clock `byte - 1` |
| 150 | Player to move wins through clock 149 |
| 151-250 | Opponent wins through clock `byte - 151` |
| 251 | Checkmate, regardless of clock and history |

**Why the gap?** At clocks 99 through 149 every move either resets
the clock to zero or reaches at least 100. In the second case only
immediate mate can preserve a forced win. The player to move therefore
has the same win test throughout that interval. [`wins_ge_99`](SolveChess/Frozen.lean)
proves this, so after a failed test at 149 the search jumps to 98.

`decode` returns `none` for the impossible codes 100-149 and the reserved
codes 252-255. For an assigned code it returns `some outcome` using the
turn, clock and repetition thresholds three and five. To check that the
byte belongs to a particular position and fixed set, use `check`.
It tests a proposed win at the cutoff and one ply later. A draw needs
both tests to fail at zero. `check_iff` proves that the verifier accepts
exactly the canonical byte.

Use `encode` for an unknown position. It settles a draw with just the
two clock-zero searches. For a suspected short win, `probe` takes a
clock hint. If either side wins there, it computes that side's cutoff.
Otherwise it falls back to `encode`. [`probe_eq`](SolveChess/ClockProfile.lean)
proves that every hint gives the same answer.

The byte stores the outcome profile. It excludes the key, fixed set,
index, moves and proof. Each of the two boundary searches may still be
enormous. The reference implementation does no caching. In particular,
starting a **new** search at a descendant can change `B`. Reusing an
old byte in a different set requires a proof.

## Scope and prior work

Mehmet Mars Seven's [Repetition does not change the game-theoretic value
of chess](https://kclpure.kcl.ac.uk/ws/portalfiles/portal/386663587/repetition-in-chess.pdf)
uses a latest-winning-clock argument for non-repeating wins. We use that
argument inside a reduction that also handles arbitrary incoming histories,
including claimable roots. Earlier work on [solving checkers](https://ijcai.org/proceedings/2005/32)
explains the risk of reusing a search result whose value depends on its path.

The new results in this repository are the exact fixed-set reduction,
the strategy translations, and the verified clock encoding for the
[Lean model](SolveChess/Game.lean). We make no claim of historical priority.
The theorems apply even to raw inputs. They do not certify that an
arbitrary supplied history arose in a legal game.

## Reproduce the results

Run the [standard checks](PLAN.md#reproduce-the-checks).
[`ClockExamples.lean`](SolveChess/ClockExamples.lean) proves the queen
classification above and audits the axioms. [`PlanChecks.lean`](PlanChecks.lean)
also runs the compiled solver on a different queen ending with 27 legal
moves and three histories. Compiled runs are regression tests. Lean's
kernel checks the general theorems independently.

# A roadmap for the whole proof

**Can we describe a way to play from move one that survives every possible
reply, in a form small enough for someone else to check?** We need one
winning strategy or two non-losing strategies. The [rules and standard
of proof](README.md) fix what each must do. The result is unknown.

[Lean now proves](SolveChess/Phase.lean) that we can cut the game at each
pawn move or capture. Between cuts we need to reason about at most 100
plies. At a cut we ask whether the next position belongs to a set
we already know how to play. The hard question is **how many different
arguments we need to cover all those positions**.

| Part of the proof | What would settle it | Status |
| --- | --- | --- |
| Rules and result | Legal play terminates and has a unique value | [Proved](SolveChess/Solution.lean) for the formal rules |
| History | Replace the opening game tree by position and clock queries | [Proved](HISTORY.md) |
| Composition | Prove the opening result by joining bounded parts of games | [Proved](SolveChess/Phase.lean) for existence of strategies |
| Local verification | Check a proposed strategy without running the full search | [Partial](SolveChess/Defense.lean) for defenses |
| Coverage | Exhibit a compact proof that includes the opening and survives every required reply | **Open. This is the main gap.** |
| Delivery | Name the result, run the strategies and independently check their guarantees | Open |

## Start with the last theorem

We want a concrete [`WeakSolution`](SolveChess/Solution.lean). Open its
definition and we should see `whiteWins`, `blackWins` or `draw`, the moves
or claims to play, and proofs of the corresponding guarantees. We already
have a [reference solver](SolveChess/FrozenPlay.lean) that would supply
these if we could finish running it on the opening.

[The first-move theorems](checks/Roadmap.lean) give three ways to finish.
Each entry below includes **every later move** required by the strategy.

| Result | What White must demonstrate | What Black must demonstrate |
| --- | --- | --- |
| White wins | One first move from which White can force mate | Nothing |
| Black wins | Nothing | A forced mate against every White first move |
| Draw | One first move from which Black cannot force mate | A way to prevent White from forcing mate after each first move |

Try both defenses first. Keep looking for forced wins wherever a defense
fails. Failure to find a defense leaves the branch open.

| White considers `1. e4` | Black considers `1... e5` | After both moves |
| --- | --- | --- |
| ![Opening. White to play, e4 indicated.](docs/boards/opening-e4.svg) | ![After e4. Black to play, e5 indicated.](docs/boards/opening-e5.svg) | ![After e4 e5. White to play.](docs/boards/opening-after-e5.svg) |

Each position has occurred once. Both moves reset the halfmove clock.
The arrows illustrate choices, with no claim about their strength.

Suppose we proved a draw on the right. Black would have a complete
answer to `1. e4` and still need answers to the other 19 first moves.
White would have handled one of Black's [20 replies](SolveChess/Examples.lean)
to `1. e4` and still need to handle the other 19, or choose another first
move. Neither opening defense would be complete. Those counts measure
obligations. There is no reason to expect equal costs per reply.

## Divide the game at pawn moves and captures

Call the side trying to force mate the **attacker**. A phase starts
with the halfmove clock at zero. One ply is one move by one side.
Play the following bounded game.

1. Checkmate by the attacker succeeds. Stalemate, checkmate by the
   other side and bare nonadjacent kings fail. As in [the history
   proof](HISTORY.md), a winning line must lead to mate, so we can
   avoid deciding every possible dead position up front.
2. The attacker needs one legal move that works. On the other turn
   every legal move must work for the attack to succeed.
3. A pawn move or capture ends the phase. Consult a predicate on the
   resulting position at clock zero. That predicate must also account
   for a reset that ends the game.
4. Every other move consumes one ply. On reaching 100 without a reset,
   only checkmate by the attacker succeeds.

The last rule comes from the defender's ability to claim a draw on
arrival or by declaring a move. A 50-move claim is optional in chess.
[PR 6](https://github.com/ElodinLaarz/solve-chess/pull/6) proves the
reduction for the whole search starting at the opening. We keep its
empty set of previously repeated keys fixed throughout. We cannot take
an arbitrary game in progress, erase its history and apply the same rule.

### What must be true at every cut?

Choose a set of positions `S` that includes the opening. We call it a
**cover** if it passes one of these tests for every member.

- **Attack cover.** The attacker can force mate or a reset into `S`.
  A reset outside `S` counts as failure.
- **Defense cover against that attacker.** Even if the attacker gets
  credit for *every* reset outside `S`, they cannot force success.
  The defender can steer every required reset back into `S` or reach
  a safe ending.

Why can't the sets just refer to themselves forever? Give each piece one
point and add the number of ranks each pawn still has to travel to
promote. A reset strictly lowers this [potential](SolveChess/Termination.lean),
including a promotion or en passant capture. Other moves cannot raise it.
The opening has 128 points, so even a loose bound gives at most 128 resets
and 129 phases. [`opening_bound`](checks/Roadmap.lean) checks the resulting
12,900-ply bound on any single path in the reduced search. This bounds
neither the number of paths nor the length of ordinary play under the rules.

[The phase theorems](SolveChess/Phase.lean) work in **both directions**.

- `opening_win` equates an attack cover with the existence of a forced win.
- `opening_defense` equates a defense cover against one color with the
  existence of a non-losing strategy for the other.
- `opening_draw` equates a draw with two defense covers, one against
  each color. They can use different sets and strategies.

The forward proofs induct on potential. For the converses we can take
all positions where the reduced win test succeeds, or all where it fails.
That choice might cost as much as solving chess. The theorems leave us
free to find **much smaller** sets and to prove membership by rules.

For example, build a defense set as the union of an opening book,
middlegame rules and proved endings. For each part, prove safety through
one phase with resets allowed into **any** part of the union. A pawn
break can leave one middlegame rule for another. A promotion can send
an ending back to a rule about a queen attack. Potential still falls
at each handoff. This lets us split the work without assuming the
opponent will cooperate in reaching an endgame.

## How might we find the sets?

**Proposal.** Work from both ends at once. Start a list of unsolved
positions from the opening today. Make proving things about *that list*
the reason to develop new endgame and middlegame theory.

### From the opening, keep only what a proof needs

Maintain a graph for each guarantee. At our turn try one move. At the
opponent's turn generate every legal reply and record an obligation for
each. A proof for a whole class of replies can discharge many edges at
once. Store a legal prefix for every open example so a reviewer can
replay it. Give each root obligation one of three states.

- **Closed** comes with a checked proof and a way to play.
- **Refuted** comes with a checked proof of the opposing guarantee.
- **Open** includes timeouts, engine evaluations and unverified tables.

Share positions with the same [`positionKey`](SolveChess/Rules.lean),
goal and remaining clock budget. The key accounts for turn, castling
rights and legal en passant opportunities. At a reset the budget is
always fresh. Inside a phase, share across clocks only with a proof.
A repeated board by itself establishes no draw.

Use proof-number search to choose which unresolved reply to work on.
Let an engine propose moves. Compare two plausible moves by the *total
new proof work* they leave, including the worst opposing reply. A less
ambitious move may let us reuse a defense we have already proved.

### From endings, prove families with useful entry conditions

Start with every legal king and queen versus king placement, both turns
and every relevant clock. Check the losing side's escapes as carefully
as the mates. Use this as a control for move generation, clock boundaries
and policy extraction. Then work backward through pawn promotion, races
and exchanges. Include every underpromotion and every opportunity to
decline a trade.

The [corner defense](SolveChess/Corner.lean) already protects Black in
1,910 cases. Try turning such facts into rules about *entering* the
defended region. Record precisely which attacking pieces may still be
present and which pawn breaks would invalidate the rule. A proof about
an ending pays off at the opening only if we can force entry or handle
every way the opponent can avoid it.

### In the middlegame, try to prove that some differences do not matter

**This is where we need a discovery.** Even within one phase, quiet
moves can rearrange most of the pieces. One early pawn move can also
create a new position with almost the whole game still to play.
Here are three unfinished ideas worth trying to break.

1. **Can a pawn barrier make distant pieces irrelevant?** Start with
   positions where neither king can be reached across a locked front.
   Allow the enemy pieces to move anywhere consistent with a few
   restrictions. Prove a response to every legal check, sacrifice and
   pawn break. Try to refute the rule by giving up material to open
   one file. If the break works, make that class of breaks a separate
   exit to prove.
2. **Can we certify a perpetual check without naming a cycle?** Describe
   a set of checking squares and legal king escapes. Give a reply for
   every king move, interposition, capture and countercheck. If a reset
   is possible, prove the new position safe. Otherwise the clock pays
   for termination. A single escape with no covered reply breaks the rule.
3. **Can one hard position stand in for many easier ones?** Try a
   simulation relation. Match every opponent move on a real board to an
   allowed move in a simplified game. Translate the simplified defense
   back to a legal action that preserves the relation. Prove the same
   implication for terminal results, clocks and claims. Look first for
   zugzwang and line-opening captures that defeat a material comparison.

For each idea, start with a candidate rule, ask for a board and legal
move that violate it, then split the rule or prove the exception.
The final proof must quantify over **every board in the class** and
every required move. Sampling can disprove a rule. To accept the rule
we need a proof that no counterexample exists.

If these classes fragment into individual boards, try a different
opening policy that reaches simpler classes. If that also fails,
compare explicit search with symbolic sets of boards represented by
Boolean formulas. Measure the size of the proof that all required
successors stay covered. A small formula describing the boards alone
does little good if its closure proof explodes.

## How would a machine check and play it?

**Proposed implementation.** A cover says which positions are acceptable
at resets. Within a phase, try a table or a proved rule giving a bound
on how late the attacker can still win.

For a fixed attacker let `T(p)` count the winning clocks among 0 through
99 in the reduced search. By [clock monotonicity](SolveChess/ClockProfile.lean)
the attacker wins exactly when the elapsed clock is less than `T(p)` in
that range. This threshold serves one attacker inside a phase. The
[full byte encoding](HISTORY.md#one-byte-for-all-clocks) also handles
claims at an arbitrary starting clock.

Here is a candidate local check. Given proposed numbers `X` from 0 to
100, compute `F(X)` at a position. Mate by the attacker scores 100.
Other terminal cases score zero. Otherwise take the maximum on an
attacking turn and the minimum on a defending turn. Score a move to
`q` by the first applicable rule.

| Move | Score |
| --- | --- |
| Mates for the attacker | 100, even on the last ply |
| Resets the clock | 100 if `X(q) > 0`, otherwise 0 |
| Anything else | `max(0, X(q) - 1)` |

Prove that `L ≤ F(L)` gives a lower bound on `T` and `F(U) ≤ U` gives
an upper bound. The intended proof inducts on the remaining search
budget. A missing entry means `L = 0` and `U = 100`, which proves
nothing. A positive lower bound at the opening wins. An upper bound
of zero rules out that attack. The exact thresholds should witness
completeness. **These local checker theorems are still open.**

The checker must also return usable actions. For an attack, try the
move certified at clock `L - 1`. A non-mating move that keeps the clock
running must strictly raise the next lower bound. A reset lowers board
potential. Prove that these facts exclude a newly claimable repetition,
as in [the reference attack](SolveChess/FrozenPlay.lean). For a defense,
choose a reply that maintains the upper bound or make the legal draw
claim, including a claim with a declared move. Prove that the selected
action works even where two rules overlap. The player should never
need to rerun the reference search.

## Which milestones would change our odds?

Run the opening search alongside the smaller experiments. The milestones
are tests of the approach. None is a prerequisite for accepting a direct
proof of the opening.

| Milestone | What counts as progress | When to change course |
| --- | --- | --- |
| **1. Make the opening measurable** | Publish all 20 first moves, tentative policies, and the first uncovered replies. Freeze [two samples](PLAN.md#which-experiments-could-change-the-plan) before tuning. | If a policy creates too many distinct positions, try one that reaches more shared defenses. |
| **2. Solve a game with repeated resets** | Target kings and all 16 pawns on their starting squares, with full promotions and claims. [Build up by pawn files](PLAN.md#which-experiments-could-change-the-plan). Publish the strategies and proofs at every completed size. | If the proof grows too quickly at two successive sizes, switch from explicit entries to rules. Keep unsolved sizes visible. |
| **3. Close real middlegame gaps** | Check at least five new goals in each frozen sample under the same budget. Show which rule made the difference. | If the rules mostly solve already easy cases, work from counterexamples on the opening frontier. |
| **4. Settle one entire first-move branch** | Prove one side can avoid losing, or can force mate, after a legal opening move against all later play. Publish the exact implication for the opening. | If the proof barely fits or shares little with other branches, try a different policy before scaling up. |
| **5. Finish the opening** | Close one attack cover or both defense covers. Replay the chosen policies and check every mandatory reply. | Any uncovered reply leaves that proof unfinished. A single checked winning strategy settles the result immediately. |

### First target for a complete game

![Two kings and all 16 pawns on their starting squares. White to play. No castling rights, no en passant, clock zero, first occurrence.](docs/boards/pawn-start.svg)

Start this test game with a fresh history. It has no castling rights
or en passant target. We make no claim that this position with this
history can arise from the standard opening.

**Aim for the 16-pawn game while measuring progress on real opening
positions.** Pawns force us to handle many irreversible decisions, promotions
and deliberate refusals to simplify. Even a solution to that game
would tell us little about coordinating a full army unless its proof
rules also close real opening obligations.

Track proof bytes including indices, distinct obligations, verification
time and peak memory separately from discovery time. Report the hardest
unresolved reply and the largest proof, even when averages look good.
Use the [cost estimates and stopping rules](PLAN.md#how-big-a-proof-can-we-afford)
to compare approaches. If checking dominates, prove that a faster move
generator agrees with `legalMoves` and check shared subproofs once.

## What would we release?

1. The named opening result and executable strategies. A player can
   enter any legal opposing reply along the strategy and receive a
   legal move or claim on the next live turn.
2. A Lean proof of `ForcesWin` or both `ForcesAtLeastDraw` guarantees
   from `initialState`. Bind the proof to the exact strategy data.
   Reconstruct every required legal move independently of the search
   logs. Reject missing replies, illegal choices and corrupted data.
3. A reproducible build, the certificate and an independent replay
   procedure. [Audit the axioms](README.md#lean-4-formalization) of the
   executable strategies separately from the erased proofs. Have
   reviewers check the rules model against the stated game as well.

To check what this roadmap proves **today**, run the following from
the repository root.

```sh
lake build --wfail
lake env lean -DwarningAsError=true checks/Roadmap.lean
```

These commands verify the phase reduction, first-move obligations and
path bound. Finding a cover small enough to publish and play remains open.

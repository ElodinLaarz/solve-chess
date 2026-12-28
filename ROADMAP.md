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

We now have [local proofs and small certificates](#what-can-we-already-check)
to build on. Lean's kernel [replays extracted certificates](#what-the-kernel-replayed).
The starts with one and with two pawns on each side are proved draws,
and two pawns win against one. The next step is [three pawns on each
side](#which-milestones-would-change-our-odds), which the present
searches have not finished.
Keep testing those same rules against replies from the real opening.

| Part of the proof | What would settle it | Status |
| --- | --- | --- |
| Rules and result | Legal play terminates and has a unique value | [Proved](SolveChess/Solution.lean) for the formal rules |
| History | Replace the opening game tree by position and clock queries | [Proved](HISTORY.md) |
| Composition | Prove the opening result by joining bounded parts of games | [Proved](SolveChess/Phase.lean) for existence of strategies |
| Local verification | Check proposed moves and replies one step at a time | [Soundness and playable strategies](#from-a-local-bound-to-a-playable-strategy) proved in PRs 9 and 10 |
| Small games | Extract and independently certify the proof for one start | [Kernel replay](#what-the-kernel-replayed) of six starts, up to two pawns on each side. Three pawns on each side remains open |
| Coverage | Exhibit a compact proof that includes the opening and survives every required reply | **Open. This is the main gap.** |
| Delivery | Name the result, run the strategies and independently check their guarantees | Open |

The [current experiment](STRATEGY.md) tests rules that cover many positions.

## Start with the last theorem

We want a concrete [`WeakSolution`](SolveChess/Solution.lean). Open its
definition and we should see `whiteWins`, `blackWins` or `draw`, the moves
or claims to play, and proofs of the corresponding guarantees. We already
have a [reference solver](SolveChess/FrozenPlay.lean) that would supply
these if we could finish running it on the opening.

[The first-move theorems](SolveChess/Roadmap.lean) give three ways to finish.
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
and 129 phases. [`opening_bound`](SolveChess/Roadmap.lean) checks the resulting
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

## What can we already check?

[PR 9](https://github.com/ElodinLaarz/solve-chess/pull/9) through [PR 13](https://github.com/ElodinLaarz/solve-chess/pull/13) were
under review when this roadmap was updated. See the
[module index](README.md#modules) for the current implementation.
The code links below record the revisions reviewed here. The
[checks in PR 8](#what-would-we-release) cover the phase reduction
independently of those PRs.

### From a local bound to a playable strategy

Fix an attacker and use the opening's empty set of blocked keys.
[PR 9](https://github.com/ElodinLaarz/solve-chess/pull/9) proves two [local tests][Bounds.lean]
sound by induction on the remaining game. At a live position in the
reduced search, `lower_sound` proves a win when the halfmove clock `k`
is below the lower bound `L`. The `upper_sound` theorem rules out that
win when `k ≥ U`, where `U` is the upper bound.
Missing entries default to `L = 0` and `U = 150`, so they say nothing
useful at a live clock. The table allows up to 150 because an attacker
can decline a claim at the start, before the automatic 75-move draw.
At clocks 100 through 149 an attacker to move can still mate or
reset. Inside an opening phase the clock only runs up to 100.

| Goal | Attacker to move | Defender to move |
| --- | --- | --- |
| Prove a win | Find one move preserving the lower bound | Check every legal reply |
| Rule out a win | Check every legal move | Find one reply that stops the attack |

At a reset the next clock is zero. For a win, the destination must
have a positive lower bound or already be mate for the attacker.
For a defense, a zero upper bound suffices if the attacker has not
mated. On a non-mating move without a reset, a winning line needs
a strictly higher lower bound and must stay below the claim threshold.
The [strategies][BoundPlay.lean] use those checks to play
moves or claim draws without rerunning the exhaustive solver. Lean's
kernel checks [a four-entry win and a 28-entry defense][BoundExamples.lean]
for the same ending at different clocks.

[PR 8 connects these bounds to covers](SolveChess/PhaseBounds.lean)
without depending on a particular table format. Each proof inducts
on the plies remaining in a phase.

- `attackCover_of_lower` uses the positions with a positive lower bound
  **plus mates** for the attacker. A capture can deliver mate and reset
  the clock even if the table omits the destination.
- `defenseCover_of_upper` uses the positions with upper bound zero,
  excluding those mates. `defenseCover_of_check` converts an accepted
  [finite defense table](SolveChess/Defense.lean) directly into a cover.

[The examples](checks/Roadmap.lean) check an unlisted mating capture
and the whole corner defense. The local conditions only need to hold
where the clock permits another move in the phase. Whether every
complete table of exact values passes the [optimized checker][checker-limits]
remains open.

[PR 10](https://github.com/ElodinLaarz/solve-chess/pull/10) proves how to [combine tables and rules][BoundRules.lean].
Take the larger valid lower bound or the smaller valid upper bound.
A table can also rely on an independently proved rule for positions
it omits. The rule that a lone king cannot force mate supplies the
missing side of [two draw proofs][DrawExamples.lean],
including all 1,910 cases in the corner defense. That is the kind of
saving we need from a middlegame rule.

### What the ending experiments measured

[PR 11](https://github.com/ElodinLaarz/solve-chess/pull/11) proves [exactness for successful lookups][Exact.lean]
in an accepted table. The compiled checks covered 375,676 positions
in the queen and bare-king families and 1,952,808 positions in
the white-pawn family, including all four promotion choices and bare
kings. Lean's kernel checked the general theorem. Certifying that
particular large table still requires a proof that it passed.

Two checks matter before claiming full coverage. The [standalone rook enumeration](https://github.com/ElodinLaarz/solve-chess/pull/11#issuecomment-7856528891)
in the measured revision omitted positions with castling rights.
A promoted rook cannot acquire
those rights, so the pawn experiment is unaffected by this omission.

The [original index check](https://github.com/ElodinLaarz/solve-chess/pull/9#issuecomment-7856524204)
could silently skip an inaccessible row. The revised [table checks][BoundTable.lean]
in PR 9 and [combined checks][BoundRules.lean] in PR 10 require every
stored entry to return its own bound. PR 10 also tests that removing
a required supporting row breaks the proof. Apply that same standard
to every extracted certificate and check that it covers the requested
root. Even a valid table can omit the position we want to solve.

[PR 12](https://github.com/ElodinLaarz/solve-chess/pull/12) extracts the part of a table needed for one
start. The player making the guarantee picks one move and the opponent
can play any legal reply. Both examples start with one occurrence at
clock zero. The arrow shows the earlier corner defense's choice.

| Measurement | White to move | Black to move |
| --- | ---: | ---: |
| Start | ![White king e1 and pawn d2 against black king e8.](docs/boards/start-d-pawn.svg) | ![Black king a8 against white king e1 and pawn a4. The arrow shows Kb8.](docs/boards/corner-draw.svg) |
| Compiled result | White wins through clock 91 with fresh history | Draw at clock zero |
| Entries in the extracted certificate | 5,658 | 251 |
| Keys visited in the original graph | 1,449,714 | 1,436,454 |
| Keys visited when play stops at a lone bishop or knight against a king | 818,905 | 805,449 |

[The independent rerun](https://github.com/ElodinLaarz/solve-chess/pull/12#issuecomment-7856530479) reproduced both certificate sizes
and checked every extracted lookup. In the draw, the lone-king rule
supplies White's guarantee without extra entries. Neither size is known
to be minimal.

**Do not use either graph count as an exact count of reachable keys.**
A legal move generator can keep going after a dead position. Stopping
at the two minor-piece promotions alone removes over 630,000 keys in
each case. The smaller counts remain upper bounds. To measure actual
games we must also account for other dead positions, fivefold repetition
and the automatic 75-move rule. The history reduction preserves the
answer to a win query. It does not establish which game histories can
reach every key in a search graph.

### What the kernel replayed

[`Replay`](SolveChess/Replay.lean) stores a certificate as a search tree
of position codes and proves that a tree whose entries all pass gives
valid bounds at every position. `lake exe endings --export` writes the
tree as Lean modules, and the kernel checks each entry. [The method and
its costs](BOUNDS.md#replaying-a-certificate-in-the-kernel) are in the
bounds notes.

| Start | Kernel-checked result | Entries |
| --- | --- | ---: |
| ![Black king a8 against white king e1 and pawn a4. Black to play.](docs/boards/corner-draw.svg) | [Draw](Certs/Corner.lean) at every clock and after every history | 183 |
| ![White king e1 and pawn d2 against black king e8. White to play.](docs/boards/start-d-pawn.svg) | [White wins](Certs/DPawn.lean) at clock zero with one occurrence | 5,658 |
| ![White king e1 and pawn d2 against black king e8 and pawn d7. White to play.](docs/boards/pawn-duel.svg) | [Draw](Certs/TwoPawn.lean) at every clock and after every history | 3,919 + 2,048 |
| ![White king e1 and pawn d2 against black king e8 and pawn e7. White to play.](docs/boards/pawn-adjacent.svg) | [Draw](Certs/Adjacent.lean) at every clock and after every history | 3,436 + 955 |
| ![White king e1 and pawns d2 and e2 against black king e8 and pawn d7. White to play.](docs/boards/pawn-two-one.svg) | [White wins](Certs/ThreePawn.lean) at clock zero with one occurrence | 90,403 |
| ![White king e1 and pawns d2 and e2 against black king e8 and pawns d7 and e7. White to play.](docs/boards/pawn-four.svg) | [Draw](Certs/FourPawn.lean) at every clock and after every history | 98,766 + 50,268 |

Each board shows a specified start at clock zero with one occurrence.
The arrow on the first board marks `Kb8`, the move of the earlier corner
rule. The replayed certificate plays `Ka7` instead.
The draws need no claim by repetition, so they hold after any history.
In each draw with two numbers the first is Black's defense and the
second is White's. Each solution carries executable strategies for the players it
names, and its axioms are `propext`, `Classical.choice` and `Quot.sound`.

**The two-pawn start was easier than this roadmap expected.** Its pawns
face each other on one file. Neither can pass, and no capture moves a
pawn off the file. A pawn promotes only after a king has taken the other
one, so the game never holds two sides with winning material. Play
reaches 2,996,852 positions, where a full four-piece family with both
promotions holds several hundred million. Competing promotions start
with the next pawn.

**The choice of move mattered more than the rule.** Taking the first
accepted move, the two defenses need 283,540 and 305,747 entries.
Preferring positions already covered brings them to 10,203 and 9,169
with no rule. Stopping where the attacker has only a king then brings
them to 3,919 and 2,048. With the first certificate's moves [the rule
alone](BOUNDS.md#smaller-certificates) saves 1% to 3%. Here the rule
paid only once the moves steered toward it.

**The plan's growth test has not been met.** [The plan](PLAN.md#which-experiments-could-change-the-plan)
stops scaling explicit tables when `log(C₂/C₁) / log(N₂/N₁)` exceeds 0.20
on two successive increases. Its first step adds Black's d-pawn to the
one-pawn win. The reachable keys grow 2.12 times and the entries from
5,658 to 5,967, which gives 0.07. A separate comparison of two draws,
from the corner benchmark to the two-pawn draw, gives 4.5 and is not one
of those steps. The keys are counted in the position graph and are upper
bounds on what legal games reach.

**A proof for one side can be found without solving the game.** With
White's e-pawn added, the walk over every reachable position passed 6
million 18 plies in and was still growing. A [search for one side alone](BOUNDS.md#searching-for-one-side-alone)
lets the side that holds the proof give up moves and positions. That can
only weaken the bounds it finds, and the usual check still tests every
reply of the other side.

- **Two pawns win against one.** The search for White's win covers
  18,650,419 positions and proves the win with 90,403 entries.
- **Two pawns each is a draw.** Each defense comes from a search of
  9,577,550 positions in which the defender never promotes and never
  lets the attacker promote. The two hold 149,034 entries.
- **Pawns on neighboring files draw as well.** A white d-pawn against a
  black e-pawn needs 4,391 entries.

From the two-pawn draw to the four-pawn draw the positions searched grow
63 times and the entries 25 times, an exponent of 0.78. From the one-pawn
win to the three-pawn win it is 0.72. Nobody has counted what play can
reach from these starts, so these figures are not the plan's test.

### How far does the opening search get?

**The pipeline that solved the two-pawn start stops on the real opening
before the sixth ply is done.** `lake exe endings --from startpos --limit 3000000`
walks every legal move from the standard start, as it did for the two
pawns. It must list every position play can reach before it solves any.

![The standard start. White to move at clock 0 with all four castling rights.](docs/boards/opening-start.svg)

The board shows the standard start with one occurrence and no en passant
target.

| Plies from the start | Positions first reached |
| ---: | ---: |
| 1 | 20 |
| 2 | 400 |
| 3 | 5,362 |
| 4 | 72,013 |
| 5 | 821,016 |

The walk stopped at its limit with 3,010,884 positions listed. It had
expanded 180,224 of the 821,016 positions five plies deep, in about 30
seconds. The first three counts match the [published counts](https://oeis.org/A083276)
of positions after each ply. The count at four plies is 65 below the
published 72,078. Those 65 were first reached earlier. They are the
start and the 64 pairs of double pawn steps that two single steps also
reach.

- **Where it breaks.** At listing. The family of the opening is the whole
  game, about 4.8 × 10<sup>44</sup> positions by [Tromp's estimate](https://github.com/tromp/ChessPositionRanking).
  The solver holds 3 × 10<sup>6</sup>.
- **What the break shows.** The pipeline computes the value of every
  position it lists and only then extracts a certificate. A weak solution
  never needs those values. The three replayed certificates use 0.02%,
  0.34% and 0.69% of the keys their starts can reach.
- **What it leaves open.** The opening result, and whether a compact
  cover exists at all. A walk that runs out of memory says nothing about
  either.
- **The cheapest assumption to relax.** Stop listing the family. Search
  forward from the start and list [only what a proof needs](#from-the-opening-keep-only-what-a-proof-needs),
  with rules and solved endings as exits. That search needs a source of
  candidate moves, since no table exists to read them from, and at the
  opening it needs middlegame rules that nobody has yet.

### What got faster?

[PR 13](https://github.com/ElodinLaarz/solve-chess/pull/13) proves that [`fastLegalMoves`][FastMoves.lean]
lists a move exactly when it is legal, even on raw positions. Together
with a single lookup per successor, it cut the [compiled check][endgame-timings]
for the pawn family from 49.9 to 13.5 seconds on 24 threads. That timing
covers table verification only. The kernel benchmark timed a single
27-move count, which fell from 0.86 to 0.16 seconds.

Membership suffices for the local tests. For path counts, prove the
fast list has no duplicates. For certificate comparisons, [keep the
same move order](https://github.com/ElodinLaarz/solve-chess/pull/13#issuecomment-7856551759) or record the tie-break. Picking a
different first acceptable move can change the size of the proof.

<!-- As each module lands on main, switch its link below to the
     relative file path. Keep measured timings tied to the tested revision. -->
[BoundTable.lean]: https://github.com/ElodinLaarz/solve-chess/blob/d7aa024952db61ee01fe92cdbbc3caefaf5db746/SolveChess/BoundTable.lean
[Bounds.lean]: https://github.com/ElodinLaarz/solve-chess/blob/d7aa024952db61ee01fe92cdbbc3caefaf5db746/SolveChess/Bounds.lean
[BoundPlay.lean]: https://github.com/ElodinLaarz/solve-chess/blob/d7aa024952db61ee01fe92cdbbc3caefaf5db746/SolveChess/BoundPlay.lean
[BoundExamples.lean]: https://github.com/ElodinLaarz/solve-chess/blob/d7aa024952db61ee01fe92cdbbc3caefaf5db746/SolveChess/BoundExamples.lean
[checker-limits]: https://github.com/ElodinLaarz/solve-chess/blob/ae4958bf9309a1d652cd5e04b7f9cb40b3cdfce6/BOUNDS.md#limits
[BoundRules.lean]: https://github.com/ElodinLaarz/solve-chess/blob/7efb243660a762ed68f4dd61f644207ab9501b04/SolveChess/BoundRules.lean
[DrawExamples.lean]: https://github.com/ElodinLaarz/solve-chess/blob/7efb243660a762ed68f4dd61f644207ab9501b04/SolveChess/DrawExamples.lean
[Exact.lean]: https://github.com/ElodinLaarz/solve-chess/blob/ae4958bf9309a1d652cd5e04b7f9cb40b3cdfce6/SolveChess/Exact.lean
[FastMoves.lean]: https://github.com/ElodinLaarz/solve-chess/blob/419f5ac5c5998284b3f1bfec37fd6a54da185324/SolveChess/FastMoves.lean#L1554-L1565
[endgame-timings]: https://github.com/ElodinLaarz/solve-chess/blob/419f5ac5c5998284b3f1bfec37fd6a54da185324/BOUNDS.md#every-three-piece-ending

## How might we find the sets?

Work from both ends at once. Keep a list of unsolved positions from
the opening. Use it to decide which endgame and middlegame rules to
prove next.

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

Use the three-piece results to prove rules about *entering* an
ending. For example, extend the [corner defense](SolveChess/Corner.lean)
by one exchange. Can Black steer the game into the defended region
or hold if White declines the trade? Record which extra pieces can be
present and which pawn breaks invalidate the rule. A proved ending
helps at the opening only if we can force entry or handle every way
the opponent can avoid it.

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

## Which milestones would change our odds?

**The next test is three pawns on each side.** The starts through [two
pawns each](#what-the-kernel-replayed) are done. Their pawns capture and
pass each other, and each draw needs a table for each side. Every one of
those defenses stops the attacker from promoting at all. Nothing yet
tests a game in which both sides hold promoted pieces.

**Two costs now bind.** The walk for one side lists every position it
can reach before it solves any, 9.6 million for the six-piece start. A
[search that keeps one move for the defender](BOUNDS.md#searching-for-one-side-alone)
lists six to nine times fewer there. With the c-pawns added it ran out
of memory after listing 16 million positions, with most of what it had
committed unused. The kernel replays 1 to 2.5 entries per second on each
thread, so the six-piece draw already takes 42 minutes on 24 threads.
Both costs must fall before another pawn is worth adding. Flat tables and
a better order of moves would cut the first. Rules that cover many
positions with one entry would cut both.

| Six pieces, done | Target for general rules |
| --- | --- |
| ![White king e1 and pawns d2 and e2 against black king e8 and pawns d7 and e7. White to play.](docs/boards/pawn-four.svg) | ![Two kings and all 16 pawns on their starting squares. White to play.](docs/boards/pawn-start.svg) |

Start each test with White to move, clock zero, one occurrence,
no castling rights and no en passant target. These are specified
starting states. We make no claim about reaching them from the
ordinary opening with that history.

**Test rules alongside tables from the first experiment.** Start with
[the three-piece win](#what-the-ending-experiments-measured), then add
one pawn at a time. If exact counts are available at three, four and
five pieces, we can apply the [growth test](PLAN.md#which-experiments-could-change-the-plan)
before trying six. Before each run, estimate memory and checking time
from a pilot run that includes promotion exits. If either exceeds the
budget, switch to rules or a smaller proof immediately. The 16-pawn
game tests whether those rules generalize.

| Milestone | What counts as progress | When to change course |
| --- | --- | --- |
| **1. Certify one extracted strategy** | **Done.** The kernel replays a 183-entry defense with the lone-king guarantee beside it, and the 5,658-entry win. | The kernel's cost per entry rose with the entries per theorem. Small theorems fixed it. |
| **2. Solve the two-pawn start** | **Done for facing pawns.** Both defenses are kernel-checked, with every promotion choice and every refusal to exchange. | The full four-piece table was not needed. The positions play can reach were enough. |
| **3. Test whether the proof scales** | **Done through six pieces.** With White's second pawn the start is a win with 90,403 entries. With Black's second pawn it is a draw with 149,034. Both are kernel-checked and both came from searches for one side alone. | The walk over every reachable position did not finish at five pieces. The eight-piece search ran out of memory and the six-piece replay takes 42 minutes. Add rules before adding pawns. |
| **4. Close real middlegame gaps** | In parallel, track all 20 opening moves. Freeze [two samples](PLAN.md#which-experiments-could-change-the-plan) before tuning. Check at least five new goals in each under the same budget. | If the rules mostly solve easy cases, work from the first uncovered replies. |
| **5. Settle one entire first-move branch** | Prove a win or defense after a legal opening move against all later play. State the exact implication for the opening. | If the proof barely fits or shares little with other branches, try a different policy. |
| **6. Finish the opening** | Close one attack cover or both defense covers and check every mandatory reply. | Any uncovered reply leaves that proof unfinished. One checked winning strategy settles the result immediately. |

Report proof bytes including indices, verification time, peak memory
and discovery time separately. Use the [cost estimates](PLAN.md#how-big-a-proof-can-we-afford)
to compare designs. Publish the hardest unresolved reply alongside
each result. The smaller starts help us choose methods. A direct
proof of the opening can skip any of them.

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

To verify the results in PR 8, run these commands from the repository root.

```sh
lake build --wfail
lake env lean -DwarningAsError=true checks/Roadmap.lean
```

To have the kernel replay the four smallest certificates, run
`lake build Certs`. Run `lake build Certs.ThreePawn` and
`lake build Certs.FourPawn` for the other two.

These commands verify the phase reduction, local cover constructions,
first-move obligations, path bound and examples. Each linked PR has its
own verification steps. Finding a cover for the opening small enough
to publish and play remains open.

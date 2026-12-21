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
| Opening | Cover every opposing move up to a specified turn | [Neither side can force mate by its fifth move](#how-soon-could-a-forced-win-end). A [computational check reaches turn nine](#how-far-does-the-e-file-defense-hold) |
| Symmetry | Reuse one defense to play both colors | [One fixed pawn file would suffice](#can-one-defense-cover-both-colors). It remains open whether any file works |
| Counterattack | Close branches with threats or repeated checks | [289 pairs on the d-file](#can-the-defender-finish-the-game-instead) and [343 e-file counterattacks](#which-exits-can-we-close-for-the-whole-game) proved in both colors. [Checking defenses](#can-repeated-checks-close-an-opening-exit) leave 19,792 open pairs. [Sharing replies](#can-two-exits-share-a-defense-after-the-attack) reduces this to 19,089 independent requests. [Fifth-move refutations](#can-we-rule-out-attacks-before-solving-an-exit) preserve the exact value with one choice in 18 pairs. [Returns](#can-a-fifth-reply-return-to-the-book) reduce the earlier book to 290,170 fifth-move requests. [Switching books](#can-we-switch-between-opening-books) and verifying additional replies leave 212,664. [Sharing fifth replies](#can-fifth-replies-share-a-continuation) leaves 156,810. [Four more defenses](checks/loops.md) leave 156,806 |
| Capture | Survive until the number of pieces falls | [Proved from move one for both colors](#can-the-defense-last-until-a-capture). The continuation can use a fresh history |
| Material | Force the attacker to give up a piece | [By the defender's third move](#how-soon-can-the-defender-take-a-piece). The opponent can [force a costly exchange](#can-a-player-force-a-clean-capture-that-quickly) if the defender insists on this deadline |
| Closed regions | Prove a whole family safe for the rest of the game | [Interlocked pawns can make mate impossible](#when-does-a-pawn-wall-end-the-game), even with 20 pieces left |
| Perpetual check | Keep a live game drawn against all replies | [A 32-piece draw with two forced checks](#can-a-perpetual-force-a-draw-with-all-32-pieces). The route to it requires cooperation |
| Opening replay | Cover all 20 first moves with shared defenses | [927,653 pairs still need a full-game defense](#what-if-several-routes-reach-the-same-position). Either move order suffices for each pair |
| Coverage | Exhibit a compact proof that includes the opening and survives every required reply | **Open. This is the main gap.** |
| Delivery | Name the result, run the strategies and independently check their guarantees | Open |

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
where the clock permits another move in the phase.
[The converse for exact tables](SolveChess/ExactComplete.lean) now holds
when the move generator is correct and every legal successor is stored.
Under those hypotheses the optimized checker accepts exactly the visible
tables with the right number of winning clocks at each row.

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
to be minimal. The [kernel replay](SolveChess/PawnDefense.lean) checks
the 251 entries, proves the start is covered and supplies both draw
strategies at every clock. [The export test](checks/Export.lean) compares
all their stored positions and bounds against a fresh extraction.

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
[BoundRules.lean]: https://github.com/ElodinLaarz/solve-chess/blob/7efb243660a762ed68f4dd61f644207ab9501b04/SolveChess/BoundRules.lean
[DrawExamples.lean]: https://github.com/ElodinLaarz/solve-chess/blob/7efb243660a762ed68f4dd61f644207ab9501b04/SolveChess/DrawExamples.lean
[Exact.lean]: https://github.com/ElodinLaarz/solve-chess/blob/ae4958bf9309a1d652cd5e04b7f9cb40b3cdfce6/SolveChess/Exact.lean
[FastMoves.lean]: https://github.com/ElodinLaarz/solve-chess/blob/419f5ac5c5998284b3f1bfec37fd6a54da185324/SolveChess/FastMoves.lean#L1554-L1565
[endgame-timings]: https://github.com/ElodinLaarz/solve-chess/blob/419f5ac5c5998284b3f1bfec37fd6a54da185324/BOUNDS.md#every-three-piece-ending

## How might we find the sets?

Work from both ends at once. Keep a list of unsolved positions from
the opening. Use it to decide which endgame and middlegame rules to
prove next.

### How soon could a forced win end?

**If White can force a win, the strategy needs at least 11 plies
in the worst case. For Black the lower bound is 12.** A ply is one
player's move. [Lean proves both bounds](SolveChess/Fifth/Result.lean)
from the standard opening. Either player can lose sooner by cooperating.
The [e-file experiment](#how-far-does-the-e-file-defense-hold) gives
computational evidence for 17 and 18 plies respectively. The bounds
leave all three outcomes possible.

#### How does the fourth-turn defense work?

The [fourth-turn proof](SolveChess/Shelter/Result.lean) introduces
the pattern used in the [fifth-turn proof](#how-can-the-defense-survive-the-fifth-attack).
Against White, Black plays `Nf6` then `Ng8`. Against Black, White
plays `a3`, `Nf3`, then `Ng1`. After the third attacking move the
defender normally moves the knight to the edge of the board, where
it protects the vulnerable pawn next to the king. On the two boards
below the attacker has just captured that pawn. The clock is zero
and the position has occurred once in each game.

| Black can answer `Qxf7+` with `Nxf7` | White can answer `Qxf2+` with `Nxf2` |
| --- | --- |
| ![Black knight on h6 can take the white queen checking on f7.](docs/boards/shelter-black.svg) | ![White knight on h3 can take the black queen checking on f2.](docs/boards/shelter-white.svg) |

#### Why one proof works on many boards

The [shelter pattern](SolveChess/Shelter/Pattern.lean) specifies 14
squares around the king. The remaining 50 can contain any pieces,
provided there is no other defending king. The attacker moves next
and has no en passant target after the knight move.

[Lean checks all 64 possible destinations](SolveChess/Shelter/Play.lean).
On seven squares the defender can recapture. The proof removes the
recapturing piece from its source and checks the resulting lines of
attack, so a pin cannot invalidate the reply. Only an enemy knight
could capture either neighbor on the back rank, and from there it
cannot give check. The other destinations either leave the king
safe or require an illegal king capture. The proof also accounts for
promotions, castling and discovered checks.

The [opening replay](SolveChess/Shelter/Opening.lean) checks whether
the third attacking move preserves the pattern. If it does, the
general theorem handles the entire fourth turn. Otherwise Lean
[tests a specific reply](SolveChess/Shelter/Test.lean) and checks
the final attacks directly. The proof covers even moves that would
expose the attacker's king. After four attacks the defender moves
next. A winning attacker must still win against this defense and
therefore needs at least one more turn.

#### What remains after four attacks?

The [exporter](Cuts.lean) merges transpositions after the third attack
and again after the fourth. The [checker](SolveChess/Shelter/Cuts.lean)
checks the resulting requests against *every* path. For each repetition
key we use the smallest halfmove clock reached. A complete defense at
that clock would also cover every later clock for that key.

| Compiled search and independent replay | Black defending | White defending |
| --- | ---: | ---: |
| Paths through three attacks | 11,048 | 11,046 |
| Paths needing a different reply | 39 | 39 |
| Paths through four attacks | 301,354 | 301,178 |
| Distinct keys after four attacks | 31,023 | 31,313 |
| Keys covered by the existing endgame bounds | 0 | 0 |
| Keys with a reply surviving the fifth attack | 31,023 | 31,313 |
| Fifth attacks checked once per key | 933,125 | 955,728 |

The independent [python-chess replay](checks/cuts.py) verified the
exported replies, all paths and the minimum clocks. The fifth turn
for this earlier policy is a computational result. The kernel proves
the [extension theorem](SolveChess/Shelter/Cuts.lean)
but has yet to check its two large finite hypotheses for these tables.

[Joining the two opening policies](SolveChess/Shelter/Join.lean) to
complete defenses would settle the game as a draw. Both coverage
hypotheses of [`finish`](SolveChess/Shelter/Result.lean) remain open.
If any required endpoint is a forced loss, the policy leading to it
must change earlier.

```sh
lake build SolveChess.Shelter.Result cuts --wfail
lake env lean -j1 -M2048 -DwarningAsError=true checks/Shelter.lean
lake exe cuts --shelter --rows > .lake/shelter.tsv
uv run checks/cuts.py .lake/shelter.tsv
```

#### How can the defense survive the fifth attack?

Keep the king's knight in reserve for one more move whenever it is
safe to do so. [The new policy](SolveChess/Fifth/Play.lean) starts
the same way as the fourth-turn defense. Then it normally develops
the other knight toward the center. That leaves the move to the
edge available to protect the king against the fifth attack.

| Black can play `3...Nc6` | The same reply would allow mate here |
| --- | --- |
| ![After e4 Nf6 Nf3 Ng8 Nc3. Black can develop the queen's knight.](docs/boards/fifth-usual.svg) | ![After e4 Nf6 Bc4 Ng8 Qh5. Black must address the threat to f7. The arrow shows Nh6.](docs/boards/fifth-urgent.svg) |

Both clocks read four. On the right the bishop protects the queen's
destination. Black can play `3...Nh6` immediately. This early knight move
occurs on eight lines for each defending color.

| The knight answers the fourth attack | The king can escape the fifth |
| --- | --- |
| ![After Qxf7+ Black can play Nxf7.](docs/boards/shelter-black.svg) | ![After Nxf7 Bxf7+ Black can take the bishop with Kxf7.](docs/boards/fifth-king.svg) |

These clocks read zero. All four positions are first occurrences
with all castling rights and no en passant target.

[The key restriction](SolveChess/Shelter/Filter.lean) applies to any
strategy that could force mate by turn five. After **each** third
reply that restores the pattern and clears en passant, the winning
strategy would have to break the pattern on the very next move.
Otherwise the same knight move handles all fifth attacks. We can even
[rule out a break](SolveChess/Shelter/Threat.lean) by checking threats
to the fixed pieces, the two forbidden knight jumps and the landing
square for the defending knight.

| Independent replay of the new defense | Black defending | White defending |
| --- | ---: | ---: |
| Third attacks | 11,048 | 11,046 |
| Third replies that leave the pattern unthreatened | 9,251 | 9,249 |
| Fourth attacks that preserve the pattern | 298,166 | 297,990 |
| Fourth attacks that break it | 2,319 | 2,319 |
| Fourth attacks after the 47 exceptional replies | 1,223 | 1,223 |

The last three rows partition the fourth attacks. For the last two
rows [the checker](SolveChess/Fifth/Test.lean) requires a legal
response that survives every fifth attack. The executable player
can find a response from the current position. It uses history
length to switch stages even when the clock resets.

[Lean proves that the player always has a legal action](SolveChess/Fifth/Join.lean)
on each live defending turn before the deadline and cannot be mated
up to and including the fifth attack. No assumption about a later
strategy is needed. To extend this to a draw, the two hypotheses of
[`Fifth.finish`](SolveChess/Fifth/Result.lean) require checked defenses
for **all** live positions left by both policies.

For either of these particular openings we also have an
[exact test for whether any continuation works](SolveChess/Horizon/Continuation.lean).
Keep the history at each live endpoint, including earlier occurrences
of possible destinations. If the attacker wins even one of those
games by force, the defender must change a move earlier. Conversely,
if the attacker cannot force a win from any endpoint, one player can
defend them all. It recalculates the reference defense on each turn.
The proof shows that switching defenses this way preserves the guarantee.

The two tests are `black_criterion` and `white_criterion` in
[Fifth.Result](SolveChess/Fifth/Result.lean). Both hypotheses of
`finish_exact` are open. The reference computation is finite and far
too expensive to run for the rest of the game.

CI checks the proof of soundness, runs the finite tests and
independently replays the moves. The separate kernel replay splits
the calculation by attacking move. It can take hours on one core.
The script uses Lake's build cache and defaults to one branch at a
time. Use `--jobs` to increase parallelism if memory allows.

```sh
lake build SolveChess.Fifth.FileCheck SolveChess.Horizon.Extra --wfail
lake env lean -j1 -M2048 -DwarningAsError=true checks/Fifth.lean
uv run checks/fifth.py --deep
python tools/verify_fifth.py
```

#### What can go wrong one turn later?

| Black must block with `g6` | White must block with `g3` |
| --- | --- |
| ![After e4 Nf6 Bc4 Ng8 Bxf7+ Kxf7 Qh5+, Black to play.](docs/boards/fifth-block.svg) | ![After a3 e5 Nf3 Bc5 Ng1 Bxf2+ Kxf2 Qh4+, White to play.](docs/boards/fifth-mirror.svg) |

Each king has lost both castling rights. The other king retains
both. Both clocks read one. In each game the defender has exactly
three legal moves and no draw claim. [Lean proves](SolveChess/Fifth/Diagonal.lean)
that any non-losing player reaching the check must block it with the
g-pawn. Both king moves lose.

On the left, `4...Kf6` allows `5.Qf5#`. The other king move,
`4...Ke6`, passes the fifth-turn test. The next two boards show why
that test alone can lead the defender into a forced loss.

| After `4...Ke6`, White has `5.Qf5+` | After the only reply, White plays `6.Qd5#` |
| --- | --- |
| ![White checks on f5. The halfmove clock reads two.](docs/boards/fifth-walk.svg) | ![After Kd6 the queen can mate on d5. The halfmove clock reads four.](docs/boards/fifth-finish.svg) |

White still has both castling rights. All four boards in this section
are first occurrences without an en passant target.

The fifth-turn certificate can use any reply that survives one more
attack. The player now prefers the pawn block. In both games a
[checked continuation](SolveChess/Fifth/Block.lean) then returns
the king to its starting square unless the queen can be taken on the
g-pawn's destination or on the h-pawn's starting square. This survives
every attack through turn six **in these two branches**. The value
after the block remains unknown.

#### Can the queen reach the same mate a different way?

| Black can play `Ke8` | White can play `Ke1` |
| --- | --- |
| ![After e4 Nf6 Bc4 Ng8 Bxf7+ Kxf7 Qf3+, Black can return home.](docs/boards/fifth-file.svg) | ![After a3 e5 Nf3 Bc5 Ng1 Bxf2+ Kxf2 Qf6+, White can return home.](docs/boards/fifth-reverse-file.svg) |

Both boards are first occurrences at clock one with no en passant
target. Only the attacking side retains castling rights. The checks
now come along the f-file. On the left, walking to e6 leads to the
same forced mate on d5. Returning to e8 is legal here because the
queen no longer controls it. [Lean checks the two forced wins and
the two defenses through turn six](SolveChess/Fifth/FileCheck.lean).
The defenses return the king home. Other replies may also work.

#### Does the player survive a sixth attack?

The independent replay found a defense on every tested line.
[The exporter](tools/FifthExport.lean) records the actual third and
fourth replies chosen by the player. [The replay](checks/sixth.py)
rebuilds all the paths from the opening, checks the moves and the
minimum clock for each key, then tries every fifth attack once per
fourth key. For each such attack it searches for a legal reply
that leaves no mate in one, or recognizes stalemate.

| Replay from the opening | Black defending | White defending |
| --- | ---: | ---: |
| Third keys | 3,036 | 3,044 |
| Fourth keys | 30,800 | 31,061 |
| Paths to those fourth keys | 301,708 | 301,532 |
| Fifth attacks checked | 934,732 | 942,709 |
| Fifth attacks with no defense | 0 | 0 |

This is a **computational result**. Lean proves that
[a successful search at each live endpoint extends the defense](SolveChess/Horizon/Extra.lean)
for two more plies. Checking that hypothesis in the kernel for
these two openings remains open. The independent replay shares work
between identical position keys because the test only uses move
legality and checkmate. It makes no claims about the game value of
different histories sharing a key.

```sh
lake build SolveChess.Fifth.Join SolveChess.Horizon.Cuts --wfail
lake env lean --run tools/FifthExport.lean > .lake/fifth.tsv
uv run checks/sixth.py .lake/fifth.tsv --jobs 2
```

#### Which repetitions can an attack allow?

**If a forced win exists, the attacker can win without ever giving
the defender a legal move back to a previous position.** This holds
even if the proposed defender would play something else. Compare
positions by board, turn, castling rights and legal en passant
availability. The halfmove clock is separate.

[The proof](SolveChess/Horizon/Direct.lean) chooses a winning move
at the latest clock where a win is still possible. Each such move
and every legal reply strictly decrease a number determined by the
position key. A checkmate has rank zero, so even a quiet mate on
halfmove 150 counts as progress. Returning to an old key would
restore its old rank. Other winning strategies might allow returns.

| Black can return to the opening | White can return to the position after `1.a3` |
| --- | --- |
| ![After Na3 Nf6 Nf3 Ng8 Nb1 Nc6 Ng1, Black can play Nb8.](docs/boards/return-black.svg) | ![After a3 Na6 Nf3 Nb4 Ng1 Nc6 Nc3 Nb8, White can play Nb1.](docs/boards/return-white.svg) |

Each board occurs here for the first time, with halfmove clock 7,
all four castling rights and no en passant target. Each arrow returns
to a key seen once at clock 0. The new clock is 8. [Lean verifies
both lines](SolveChess/Fifth/Return.lean) and proves that neither
return permits a draw claim by declaring that move. The second
occurrence alone does not settle the game.

[The revised defender](SolveChess/Horizon/Return.lean) follows the
opening on lines without repeated keys or offered returns. It takes
an offered return, then uses the reference defense with the actual
history. If the attacker repeats a key, the reference defense also
takes over. This changes which opening decisions we insist on keeping.

Stop just **after** the fourth reply to each attacker, at ply 8
against White and ply 9 against Black. Every retained history has
at most one occurrence of each key. We can therefore use the search
with no previously repeated keys. At each distinct key, [the smallest
retained clock](SolveChess/Horizon/Minimum.lean) gives the attacker
the most time. [Lean proves](SolveChess/Fifth/Reduced.lean) a
non-losing defense preserving the retained decisions exists exactly
when the attacker cannot force a win at any of these minima.
One winning row would force a change to the opening policy. It
would leave the result of chess open.

| After the fourth reply | Black defending | White defending |
| --- | ---: | ---: |
| Paths before filtering | 301,708 | 301,532 |
| Paths without a repeated key | 296,828 | 296,712 |
| Paths also excluding offered returns | 292,795 | 292,759 |
| Distinct keys before filtering | 30,395 | 30,654 |
| Distinct keys after removing repetitions alone | 30,395 | 30,654 |
| Distinct keys after both tests | 30,394 | 30,653 |
| Retained keys with an increased minimum clock | 32 | 31 |

These are [independent replay counts](checks/direct.py). Removing
17,686 paths saves only two distinct keys because so many lines
transpose. The [compiled checker](Requests.lean) replayed the
61,047 exported lines and checked coverage against the Lean player.
It accepts a row only at a clock no higher than the one it covers.
[The soundness theorem](SolveChess/Horizon/Requests.lean) allows
the generator to be untrusted.

To use `Fifth.finish_requests` for a draw we still need kernel proofs
of coverage for the concrete tables and of safety for **every** row.
The executable run measures coverage only. The reference defense is
too expensive to use for the full game.

```sh
lake build requests --wfail
lake env lean -j1 -M2048 -DwarningAsError=true checks/Direct.lean
lake env lean --run tools/FifthExport.lean > .lake/fifth.tsv
uv run checks/direct.py .lake/fifth.tsv --keys > .lake/direct.tsv
lake exe requests .lake/direct.tsv
python tools/verify_fifth.py
```

#### Can defenses reuse positions from another line?

Yes. [The checker](SolveChess/Horizon/Replies.lean) only needs
positions where the attacker moves. At the specified clock it
tries every legal attack. Each must allow at least one legal reply
that reaches a stored position or an exit at a sufficient clock.
An exit is a position that still needs a separate defense.

Now a reply can reach an earlier layer by a different move order.
The clock must be at least the one in the table. A pawn move or
capture must reach a position covered at zero. The proof handles
cycles by the same local bounds that support the [table player](BOUNDS.md).
To play a missing defensive turn, minimize the required clock over
its legal moves. This respects both an immediate claim at 100 and a
claim by declaring a quiet move at 99.

[The generator](checks/replies.py) starts with the same opening and
prefers a return to a covered position whenever possible. It uses
the earlier player's reply otherwise. This can change the defense
even on a line without any repeated position.

| After four replies | Black defending | White defending |
| --- | ---: | ---: |
| Stored positions before the exits | 3,304 | 3,312 |
| Fourth attacks answered by an earlier layer, counted by key | 252 | 253 |
| Distinct exits | 30,148 | 30,406 |

The compiled checker accepted both starting positions and all
internal replies. This leaves **60,554 exits**, 493 fewer than
the previous method. The two methods allow different decisions.
Neither count is a lower bound on what a proof must contain.

For a draw, `Replies.finish` requires kernel proofs for the concrete
tables and a verified pair of bounds covering the exits. That would
give a player using lookups and local move generation throughout
the opening. A loss at an exit could still be avoided by changing
one of the replies. The [forced cycle test](#can-a-perpetual-force-a-draw-with-all-32-pieces)
alone resolves none of these exits. [Independent replay](checks/perpetual.py)
found at least two moves avoiding immediate mate in each one.

```sh
lake build requests --wfail
lake env lean --run tools/FifthExport.lean > .lake/fifth.tsv
uv run checks/replies.py .lake/fifth.tsv > .lake/replies.tsv
lake exe requests --replies .lake/replies.tsv
uv run checks/perpetual.py .lake/replies.tsv
```

#### Can one defense cover both colors?

**Yes, if Black can hold with one fixed double pawn push against all
20 first moves.** Pick a file in advance. As Black, move that pawn
two squares on the first turn. As White, move the corresponding pawn
one square on each of the first two turns, whatever Black plays.
The opponent moves once in each case.

| Direct, `1.e4 d5` | Split, `1.d3 e5 2.d4` |
| --- | --- |
| ![White to move, clock 0, all castling rights, raw en passant target d6, first occurrence.](docs/boards/split-direct.svg) | ![Black to move, clock 0, all castling rights, no en passant target, first occurrence.](docs/boards/split-delayed.svg) |

Reflect the ranks and swap colors, including the player to move.
The files stay fixed, so kings and queens keep their files and
castling stays on the same wing. The double push sets a raw en
passant target. No opposing pawn can capture there, so the
[repetition keys match](SolveChess/Reflect/Routes.lean). Every key in
each history occurs once and the last pawn move resets both clocks.
[Lean checks](SolveChess/Reflect/Match.lean) both move orders on all
eight files and proves that a forced win for either color on one
side is equivalent to a forced win for the opposite color on the other.

For any fixed file, [these three statements are equivalent](SolveChess/Reflect/Criterion.lean).

1. Black has a non-losing strategy that always starts with that double push.
2. White has a non-losing strategy that starts with those two single steps.
3. In all 20 direct positions, White cannot force a win.

Any one would prove a draw. **We have yet to establish any of them
for even one file.** Chess could still be drawn if all eight plans fail.

The [converse gives constraints on winning strategies](SolveChess/Reflect/Choice.lean).
If White wins, one first move must beat all eight double pushes. If
Black wins, take its actual answer to each single step and reflect that
answer. This gives White a first move that beats the double push on that
file. Black's winning strategy must therefore avoid that push against
the reflected move. The witnesses for different files can differ.

[One table](SolveChess/Reflect/Table.lean) can now supply both players.
It starts at the 20 direct positions and stores turns with White
attacking. After the split opening, White consults the same defense
with [ranks and colors reversed](SolveChess/Reflect/Bounds.lean).
The [d-file experiment](checks/split.py) gives the following counts.

| Stage | Distinct positions |
| --- | ---: |
| After Black's first reply | 20 |
| After the second | 269 |
| After the third | 3,020 |
| After the fourth, with White to play | 30,715 |

The compiled checker verified the 20 starts and every attack from the
3,309 internal positions. At each exit it replayed both move orders,
eight plies for the direct line and nine for the split line. Every
pair had matching clocks and reflected keys, with no repeated key in
either history. The generator rejects replies that allow immediate mate.
The first version leaves **30,715 pairs**, compared with 60,554
individual exits for the earlier defenses. The players choose different
moves in these experiments. Neither set of exits has been proved safe.
We can [change some replies and finish by force](#can-the-defender-finish-the-game-instead).

If either color wins chess, [`decisive_pair`](SolveChess/Reflect/Paired.lean)
proves that every table passing these checks must contain a pair of
reachable positions where White wins the direct game and Black wins
the split game. A single lost exit could reflect a poor reply earlier
in the table.

To prove a draw, `solve_pairs` lets us choose which side to defend in
each pair. Prove that Black can hold the direct game or that White can
hold the split game. This construction uses the expensive reference
search. For a player that uses only local lookups and move generation,
`finish_table` needs a verified clock bound against White covering all
direct exits. Both routes still require a kernel replay of the concrete
table checks.

```sh
lake build requests SolveChess.Reflect.Choice SolveChess.Reflect.Trap --wfail
lake env lean -j1 -M2048 -DwarningAsError=true checks/Reflect.lean
uv run checks/split.py > .lake/split.tsv
lake exe requests --split d .lake/split.tsv
```

**Why be careful about captures?** An earlier policy sent the d-pawn
after three pieces. The [verified counterexample](SolveChess/Reflect/Trap.lean)
works in both move orders. Each target has occurred once, with clock
zero, all castling rights and no en passant target.

| `1.e4 d5 2.Qh5 dxe4 3.Nf3 exf3 4.Bc4 fxg2` | `1.d3 e5 2.d4 Qh4 3.dxe5 Nf6 4.exf6 Bc5 5.fxg7` |
| --- | --- |
| ![White to move. The bishop can take on f7 with check.](docs/boards/split-trap-direct.svg) | ![Black to move. The bishop can take on f2 with check.](docs/boards/split-trap-delayed.svg) |
| `5.Bxf7+ Kd7 6.Qd5#` | `5...Bxf2+ 6.Kd2 Qd4#` |

The king has only one legal reply to the bishop check in each case.
Any non-losing strategy must depart from this sequence earlier.
The d-file table above chooses a different continuation.

#### Can the defender finish the game instead?

Yes. [Lean proves](SolveChess/Reflect/QueenResult.lean) that **289
pairs of positions are won by the player whose turn it is**. These
positions arise just before the fourth reply in the d-file experiment.
Black wins in the direct game and White wins in the split game. Any
non-losing strategy for the other player must avoid playing its part
of the corresponding line.

| Direct, `1.d3 d5 2.Kd2 c6 3.Kc3 e6 4.Qd2` | Split, `1.d3 d6 2.d4 Kd7 3.c3 Kc6 4.e3 Qd7` |
| --- | --- |
| ![Black to move. Qa5 checks the king on c3. Clock one, only Black may castle, no en passant target, first occurrence.](docs/boards/queen-counter-black.svg) | ![White to move. Qa4 checks the king on c6. Clock one, only White may castle, no en passant target, first occurrence.](docs/boards/queen-counter-white.svg) |

The exposed king has lost both castling rights. Both clocks are one.
Every position in both histories has occurred once. Here are all the
answers to the queen check and one way to finish against each.

| After `4...Qa5+` | After `5.Qa4+` |
| --- | --- |
| `5.b4 Qxb4#` | `5...b5 6.Qxb5#` |
| `5.Kd4 Qc5+ 6.Ke5 Bd6#` | `5...Kd5 6.Qc4+ Ke4 7.Bd3#` |
| `5.Kb3 Qb5+ 6.Kc3 Qb4#` | `5...Kb6 6.Qb4+ Kc6 7.Qb5#` |
| `5.Kb3 Qb5+ 6.Qb4 Qxb4#` | `5...Kb6 6.Qb4+ Qb5 7.Qxb5#` |

The [counterattack test](SolveChess/Horizon/Counter.lean) tries a
short list of attacking moves and covers every legal reply. A
stalemate fails. Even if the actual clock or an earlier occurrence
permits a claim, the successful test gives a defense for every clock.
To prove a win, we also check the clock and history. The
[player](SolveChess/Horizon/CounterPlay.lean) uses the first depth at
which the test succeeds. Every chosen move and every legal reply
must shorten the remaining mate, even when a pawn move or capture
resets the clock. Lean proves the player meets its deadline.
[`counterChecks`](checks/Counter.lean) also plays out every reply.

The kernel checks [each case](SolveChess/Reflect/QueenData.lean).
Of the 289 pairs, 143 have a one-ply certificate, 127 have a
three-ply certificate and 19 have a five-ply certificate. These
are upper bounds on the number of plies needed. The paths require
cooperation before the counterattack starts.

#### How small can this reply table get?

The [generator](checks/counter.py) found the counterattacks among
34,666 distinct fourth attacks. It replaced the old replies on those
lines and added 499 internal positions, including the checkmates.
This leaves 30,435 open pairs. The decrease is 280 because different
attacks can lead to the same position.

Keeping those **3,808 internal rows fixed**, the smallest number
of exits is **29,930**. There are two checks on that number.

1. [Choose replies](checks/pack.py) so that multiple attacks lead to
   the same exit. Of the fourth attacks, 379 have a reply inside the
   table. Group the others by shared legal destinations. Each group
   can be optimized independently. The compiled checker accepts the
   result, including the clock on every lookup and both histories
   at each exit.
2. Exhibit 29,930 attacks that cannot return to an internal row at
   the required clock. Label every legal reply position by its
   attack number. No position can carry two labels, so those attacks
   require separate exits. [Lean proves this counting argument](SolveChess/Horizon/Packing.lean)
   for any labeling. The compiled checker verifies the labels for
   this particular table. A hash collision between attacks would
   fail the check.

The minimum applies to this choice of internal positions, clocks
and reply checker. The revised table includes 56 exits absent from
the original 30,715. The defender avoids some old exits without
having to solve them. Changing earlier play or proving a rule for a
family of positions could reduce the work further. The numerical
coverage and minimum checks run as compiled programs. Kernel replay
of the entire table and defenses for the 29,930 remaining pairs are
still open.

```sh
lake build counterChecks requests --wfail
lake exe counterChecks
uv run checks/split.py > .lake/split.tsv
uv run checks/counter.py .lake/split.tsv > .lake/counter.tsv
lake exe requests --split d .lake/counter.tsv
uv run checks/pack.py .lake/counter.tsv --witness .lake/disjoint.txt > .lake/packed.tsv
lake exe requests --split d .lake/packed.tsv --minimum .lake/disjoint.txt
```

#### Which fixed first replies are worth testing?

Test **c and d** next. A single-file plan must answer all 20 first
moves. Choosing by the smallest table alone misses how difficult the
hardest reply may be. For example, the e-file plan can leave Black
a pawn down on move two. The 2,106 fewer exits below give no
evidence that Black can defend those positions.

We [searched all 160 direct positions](checks/screen.py) with
Stockfish 18, one thread, 32 MiB of hash and a fresh game at each
root. The scores are centipawns from White's perspective. Each
maximum is the worst case for Black among the 20 moves. The median
and the last column use the [million-node run](checks/opening_screen.tsv).

| File | Maximum at 100,000 nodes | Maximum at 1,000,000 nodes | Median | Above +100 |
| --- | ---: | ---: | ---: | ---: |
| a | +91 | +96 | +45 | 0 |
| b | +160 | +163 | +58 | 5 |
| c | +79 | +68 | +8.5 | 0 |
| d | +80 | +75 | -4.5 | 0 |
| e | +141 | +134 | +5 | 2 |
| f | +169 | +165 | +51.5 | 1 |
| g | +213 | +211 | +126.5 | 15 |
| h | +123 | +118 | +55.5 | 4 |

Files a, c and d stayed below +100 in both runs. This threshold
is a way to rank searches. No file has been proved safe or refuted
by this test. The two largest e-file evaluations also switched
order. The estimates may change with more search. Keep the e-file
book as a benchmark for comparing certificates. Before extending
it, compare the cost of proving the hardest continuations on c and d.

To rerun with the [Stockfish 18 release](https://github.com/official-stockfish/Stockfish/releases/tag/sf_18),
use the Windows x86-64 AVX2 binary or a compatible build. The script
checks both move orders and analyzes only the direct positions.
No engine scores enter the Lean proofs.

```sh
uv run checks/screen.py /path/to/stockfish > .lake/screen.tsv
uv run checks/screen.py /path/to/stockfish --nodes 1000000 > .lake/screen-deep.tsv
```

#### What can an earlier change buy?

Changing the first reply and developing a knight before the bishop
leaves **27,824 pairs** after four replies. That is 2,106 fewer than
the minimum for the fixed d-file rows. The two openings reach
different positions. Neither count measures how many games we solved.

The [e-file search](checks/develop.py) tries to answer every attack
without allowing mate in one. Unless Black gives mate, it rejects
moves that leave Black more than a pawn down, even after a White
capture and a possible immediate recapture on the same square.
We use values of 1 for a pawn,
3 for a knight or bishop, 5 for a rook and 9 for a queen. This filter
guides the search. The actual proof obligations are about checkmate.
If no fourth reply passes, the search revisits the third reply.
It rejected 28 earlier choices that way.

| Turn after the opening push | Distinct attacks | Mating replies | Distinct other destinations |
| --- | ---: | ---: | ---: |
| Second | 269 | 2 | 267 |
| Third | 3,056 | 22 | 3,029 |
| Fourth | 29,671 | 125 | 27,847 |

Of the last 27,847 destinations, 23 return to internal positions at
a sufficient clock. The table has 3,316 internal rows, including
the 20 roots. The defender can end 148 lines with a queen move and
one with a knight move. Here is the knight mate in both move orders.

| Direct, `1.d3 e5 2.Kd2 Nc6 3.c4 Bb4+ 4.Kc2` | Split, `1.e3 d6 2.e4 Kd7 3.Nc3 c5 4.Bb5+ Kc7` |
| --- | --- |
| ![Black to move. Nd4 mates. Only Black may castle.](docs/boards/develop-direct.svg) | ![White to move. Nd5 mates. Only White may castle.](docs/boards/develop-split.svg) |

Both clocks read two. There is no en passant target. Every position
has occurred once in each history. The king that moved has lost both
castling rights. Reaching the diagrams requires the opponent's help.

The [mate rule](SolveChess/Horizon/Close.lean) tests king moves and
looks for a second piece that can take the checker. To rule out a
block, it marks empty squares that a piece other than the king might
reach. If the check still works on this crowded board, no legal
interposition can stop it. A pinned piece can cause the test to miss
a mate. The test also declines boards with an en passant target.
The kernel has checked the [149 pairs of histories](SolveChess/Reflect/LineData.lean)
and [both winning players](SolveChess/Reflect/LineResult.lean).

#### How far does the e-file defense hold?

**The computational check reaches the ninth attack by either color.**
Use the two [original timed books](#when-should-two-attacks-stay-separate)
before sharing replies. Together their 19,794 and 20,161 exits give
20,523 distinct rows. The [search](checks/rush.cpp) found **no forced
mate in five attacks** at any of them. The [independent audit](checks/rush.py)
agreed on the 500,637 legal first attacks, which ones check and the
counts for 17,239,458 replies. It does not check the deeper plies.

[Lean proves](SolveChess/Reflect/Play.lean) that a book passing
`Develop.check` with three rounds after the first reply and a negative
five-attack test on all exits would defend through ply 18 as Black
and ply 19 as White. White spends an extra ply splitting the opening
pawn move. The result rules out a forced win by either side's ninth
move under those hypotheses. The table check ran in compiled Lean
and the exit search in C++. **Kernel replay of those computations
remains open.** The [shared replies](#can-two-exits-share-a-defense-after-the-attack)
can change the earliest arrival time, so the deadline uses neither
reduced plan.

To reproduce, generate the two original books and run the following
commands. The last two commands play through the deadline in each
color. A question mark asks the defender to choose. The player checks
the book when it starts. Run the exit search separately to test the
deadline. A finite defense can give up a queen as long as the opponent
cannot force mate by the deadline.

```sh
lake build requests --wfail
g++ -std=c++20 -O3 checks/rush.cpp -o .lake/rush
book=.lake/queen-material-joint-book.tsv
awk '$2 == "exit"' .lake/queen-joint-book.tsv "$book" | sort -u > .lake/ninth.tsv
.lake/rush --audit .lake/ninth.tsv > .lake/ninth-audit.txt
uv run checks/rush.py .lake/ninth.tsv .lake/ninth-audit.txt --allow-material-loss
.lake/rush 5 .lake/ninth.tsv
.lake/build/bin/requests --develop "$book" --play-nine black \
  a2a3 '?' b2b4 '?' f2f4 '?' c1b2 '?' g2g3 '?' g3h4 '?' d2d3 '?' e2e3 '?' g1f3 '?'
.lake/build/bin/requests --develop "$book" --play-nine white \
  '?' a7a6 '?' b7b5 '?' f7f5 '?' c8b7 '?' g7g6 '?' g6h5 '?' a6a5 '?' e7e6 '?' g8f6 '?'
```

**Earlier eight-turn check.** On the original 27,824 exits, the
[deadline theorem](SolveChess/Reflect/Deadline.lean) shows that
an earlier forced win, including a win on turn eight, would require
a forced mate for White in at most four more attacks at a direct exit.
The theorem uses two checks.

1. The [opening checker](SolveChess/Reflect/Develop.lean) verifies the
   20 roots and every internal attack. Each reply must mate, return
   to a covered position, or leave at a listed exit. Alongside the
   clock it checks the earliest turn for each key. A shortcut into
   a later row would otherwise leave the attacker extra moves.
   Compiled Lean accepted the table and replayed both histories at
   every exit.
2. The [independent search](checks/rush.cpp) found zero forced mates
   within four attacks on the 27,824 direct exits. It considers all
   legal attacks until the last turn, when only checks can mate.
   A single legal escape refutes a proposed attack. Stalemate also
   refutes it. The search ignores draw claims, giving the attacker
   every opportunity to finish. A [second implementation](checks/rush.py)
   agreed on all 691,215 first attacks, which ones check, and the
   counts for 22,969,124 replies. This comparison covers the first
   two plies at each exit.

Lean proves that these hypotheses suffice and [constructs the two
players](SolveChess/Reflect/Play.lean). To answer an attack, look
for a legal move back into the table or one that ends the game.
After the cut, look for a reply that prevents mate in the remaining
turns. Black defends through ply 16 and White through ply 17 because
White spends an extra ply on the split opening.

**The kernel has yet to replay the two large computations.** Even
with that replay, the full-game result would still be open.
`Develop.finish` needs a verified continuation bound at each exit.
A single forced win for White at any exit could require changing
earlier replies. The exchange filter gives no guarantee beyond the
immediate recapture.

```sh
lake build requests SolveChess.Reflect.LineResult SolveChess.Reflect.EarlyResult SolveChess.Reflect.FirstCheck --wfail
lake env lean -j1 -M2048 -DwarningAsError=true checks/Develop.lean
uv run checks/develop.py --lean .lake/LineData.lean > .lake/develop.tsv
git diff --no-index SolveChess/Reflect/LineData.lean .lake/LineData.lean
lake exe requests --develop .lake/develop.tsv
g++ -std=c++20 -O3 checks/rush.cpp -o .lake/rush
.lake/rush --audit .lake/develop.tsv > .lake/rush-audit.txt
uv run checks/rush.py .lake/develop.tsv .lake/rush-audit.txt
.lake/rush 4 .lake/develop.tsv
```

To play a line, name the defending color. Give the moves from the
start in UCI notation and use `?` for the player's choices. A specified
defensive move must agree with the player. The commands below replay
the two diagrams through mate. The player checks the opening table
at startup. Run the separate exit search above to check the deadline.

```sh
lake exe requests --develop .lake/develop.tsv --play black d2d3 '?' e1d2 '?' c2c4 '?' d2c2 '?'
lake exe requests --develop .lake/develop.tsv --play white '?' d7d6 '?' e8d7 '?' c7c5 '?' d7c7 '?'
```

#### Which exits can we close for the whole game?

**Fourteen of the 27,824 exits are wins for the defender.**
At each exit White moves first in the direct game. Two are already
checkmate. In eight more Black can mate on the next move whatever
White plays. The other four certificates use at most two, two, three
and five further Black moves. The [kernel proof](SolveChess/Reflect/FinishResult.lean)
checks both move orders, including the actual clocks and histories.
Keeping the original opening leaves 27,810 pairs.

Consider the exit with the longest certificate. The arrows show one
of three legal escapes.

| Direct, `1.d3 e5 2.Bf4 Nc6 3.Kd2 Bb4+ 4.Ke3 exf4+` | Split, `1.e3 d6 2.e4 Bf5 3.Nc3 Kd7 4.Bb5+ Ke6 5.exf5+` |
| --- | --- |
| ![White to move. The king can take on f4. Only Black retains castling rights.](docs/boards/finish-direct.svg) | ![Black to move. The king can take on f5. Only White retains castling rights.](docs/boards/finish-split.svg) |

Both clocks are zero, neither game has an en passant target and no
position has repeated. Both castling rights remain for Black on the
left and White on the right. Following the arrows can lead to
`5.Kxf4 Qf6+ 6.Kg4 d5+ 7.Kh5 Qh6#` and
`5...Kxf5 6.Qf3+ Kg5 7.d4+ Kh4 8.Qh3#`.
White could instead try `5.Ke4` or `5.Kf3` on the left. The
[tree checker](SolveChess/Reflect/FinishSound.lean) requires an answer
to every legal move at every branch. The opponent must cooperate
to reach the diagrams. From there the defender can force mate.

**Changing earlier replies has a larger effect.** We tried a checking
counterattack as early as Black's second move. The [search](checks/rush.cpp)
examined 70,412 moves from 3,316 internal rows. It found 777 wins
counting different ways of reaching the same position. A [second
search](checks/close.py) rebuilt a tree for each of 343 distinct
attacks. Lean verified [all 343 trees](SolveChess/Reflect/GuardData.lean)
and [the winning players in both colors](SolveChess/Reflect/GuardResult.lean).
The 14 original exits are included in these trees.

Keep every position after a defending move in the trees. This gives
820 distinct positions, including 460 checkmates and 360 positions
where play continues. Each supports two guarantees.

* **Win.** If no position has repeated and the halfmove clock is below
  90, the [player](SolveChess/Reflect/FinishInside.lean) can start
  there and force mate within ten plies. It chooses a tree once so
  that the deadline stays fixed. The [replay](checks/Finish.lean)
  checked these conditions and both histories for all 820 pairs.
* **Avoid losing.** At any clock and with any earlier history,
  [every opposing move has a reply back into the set](SolveChess/Reflect/FinishZone.lean).
  A draw claim may stop the win. The [defending player](SolveChess/Reflect/Protected.lean)
  can choose any safe reply and need not follow the fastest mate.

**What if we start one move earlier?** The [first-move proof](SolveChess/Reflect/FinishFirst.lean)
plays the recorded reply and then hands the game to the winning
player. It uses the history length to recognize the first turn,
so a capture that resets the clock cannot restart the plan.
This gives a win within eleven plies from the position where the
defender makes the choice. Across both move orders the replay checked
3,280 distinct position keys. All 1,640 before the reply are live.
After the reply, 720 are live and 920 are checkmates. These are
positions along the trees, many of which share a continuation.
The kernel verified the trees and the general first-move argument.
The count and the replay of the 820 pairs are executable checks.

The revised table keeps 3,263 original rows and adds all 820
protected positions with a minimum clock of zero. Compiled Lean
checked all 4,083 rows and both histories at each remaining exit.

| What happened to the original pairs? | Pairs |
| --- | ---: |
| Solved by a counterattack | 14 |
| Avoided by changing replies | 2,186 |
| Still need a full-game defense | **25,624** |

All remaining pairs came from the original table. A fresh search
found no forced mate in four more attacks. The independent replay
agreed on 637,507 first attacks and the counts for 21,212,224 replies.
The kernel still needs to replay the full opening coverage check.
To obtain a draw from [`Guard.solve`](SolveChess/Reflect/GuardResult.lean)
we also need a verified continuation at every remaining exit or
another change of replies. The new count is an upper bound on the
number of pairs needed by this approach.

To reproduce the reduction, start with `.lake/develop.tsv` and
`.lake/rush` from the previous section.

```sh
lake build SolveChess.Reflect.FinishFirst requests --wfail
.lake/rush --solve-exits .lake/develop.tsv > .lake/solved.tsv
uv run checks/finish.py .lake/solved.tsv > .lake/FinishData.lean
git diff --no-index SolveChess/Reflect/FinishData.lean .lake/FinishData.lean
.lake/rush --counterattacks .lake/develop.tsv > .lake/counters.txt
uv run checks/close.py .lake/develop.tsv .lake/counters.txt .lake/GuardData.lean > .lake/guard.tsv
git diff --no-index SolveChess/Reflect/GuardData.lean .lake/GuardData.lean
lake env lean -j1 -M2048 -DwarningAsError=true --run checks/Finish.lean .lake/guard.tsv
lake exe requests --develop .lake/develop.tsv --remaining
lake exe requests --develop .lake/guard.tsv
.lake/rush --audit .lake/guard.tsv > .lake/guard-audit.txt
uv run checks/rush.py .lake/guard.tsv .lake/guard-audit.txt
.lake/rush 4 .lake/guard.tsv
```

To play the two examples, give the opening moves up to the diagram,
then use `--` to start the defense and `?` for its replies.

```sh
.lake/build/bin/requests --protect .lake/guard.tsv black d2d3 e7e5 c1f4 b8c6 e1d2 f8b4 d2e3 e5f4 -- e3f4 '?' f4g4 '?' g4h5 '?'
.lake/build/bin/requests --protect .lake/guard.tsv white e2e3 d7d6 e3e4 c8f5 b1c3 e8d7 f1b5 d7e6 e4f5 -- e6f5 '?' f5g5 '?' g5h4 '?'
```

#### Can two opening defenses share their proofs?

**Yes. A second book closes 23 pairs in the first.** One more pair
closes when we check a new continuation against the combined bounds.
That leaves **23,395 pairs** before the [search with non-checks](#can-a-quiet-move-beat-every-sequence-of-checks).

There are two separate ways to reduce the work.

1. **Change the replies.** The [search](checks/optimize.cpp) revisits
   Black's second and third moves together. It counts how many distinct
   fourth attacks White can make across all lines. Giving up a familiar
   reply on one line can let several lines share the same position.
   The search then reuses as many fourth replies as it can.
2. **Keep the replies fixed and solve exits.** For each position, take
   the smaller of two verified upper bounds on White's winning clock.
   The [merge proof](SolveChess/Reflect/OpeningReplay.lean) permits the
   two defenses to choose different moves. Its indexed scan gives the
   same outstanding rows as the original position-by-position test.
   A batch checked against the merged bound can only remove obligations.

**Changing the replies.** Starting from the 25,624 open pairs above,
the compact book avoids 8,343 and introduces 6,138. The two books
share 17,281 keys. The new clock is lower on 71 of them, unchanged
on 16,305 and higher on 905. We compare each bound with the clock
required by the new book, even when the board looks identical.
The compact book has 3,642 internal positions and **23,419 exits**.

A wider search favors positions with more legal replies, giving
3,817 internal positions and 29,583 exits. Compiled Lean accepted
both books, checked their closed defenses independently and replayed
both move orders for every exit. At all 23,419 compact exits, the
finite search found no forced mate in four attacks. The independent
replay agreed on 578,575 first attacks and counts for 18,736,595
replies. The finite search gives no full-game bound.

**Holding the compact book fixed.** We [searched the wider book](checks/combine.py)
for positions where the defender can force mate by checking on
every turn. The kernel verified [32 trees](SolveChess/Reflect/AlternateData.lean)
and the [winning strategies](SolveChess/Reflect/Combine.lean) in both
colors. Twenty-three have exactly the same histories in the compact
book. The remaining nine have no matching exit there.

| Defense available to the fixed book | Pairs still open |
| --- | ---: |
| Original counterattacks | 23,419 |
| Merge the 32 alternate counterattacks | 23,396 |
| Verify a reply and its mating destination | 23,396 |
| Prove the preceding exit can use that reply | **23,395** |

These 24 wins all come from the 6,138 new exits. Six start at clock
zero, sixteen at one and two at six. An independent trial also merged
the two-pawn defenses from [Duel](SolveChess/Duel/Proof.lean) and
[PR 14](https://github.com/ElodinLaarz/solve-chess/pull/14) at
`938174a`. They covered zero compact exits. The reproduction below
requires only the [replay checker](SolveChess/Replay.lean) from that PR,
included here unchanged.

**Why does the last pair take two checks?** Each king has just one
legal escape. Checking the defender's reply establishes the bound
after that escape. The exit itself still needs a proof that every
legal move leads into a covered position.

| Direct, `1.Nc3 e5 2.f4 Bb4 3.Kf2 Qh4+ 4.Ke3 Qxf4+` | Split, `1.e3 Nc6 2.e4 f5 3.Bb5 Kf7 4.Qh5+ Ke6 5.Qxf5+` |
| --- | --- |
| ![White to move. Kd3 is forced. Only Black retains castling rights.](docs/boards/combine-direct.svg) | ![Black to move. Kd6 is forced. Only White retains castling rights.](docs/boards/combine-split.svg) |

Both clocks are zero, no position has repeated and neither game
has an en passant target. Only Black retains both castling rights
on the left. Only White retains them on the right. The forced lines
are `5.Kd3 Qd4#` and `5...Kd6 6.Qd5#`. Across the 24 matched pairs,
[playing both strategies](checks/lines.py) against every legal escape
gives 58 lines ending in mate.

**What if a planned continuation turns out to lose?** The
[alternative reply theorem](SolveChess/Reflect/Alternatives.lean)
allows a new reply outside the exit list. For each attack, one
reply into the internal table or one verified continuation at the
required clock suffices. Compiled Lean checked that in the wider
book every attack can return to the table or has at least four
distinct reply keys. If the game has a decisive result, the theorem
requires an attack that beats **every** legal reply at the recorded
clocks with empty repetition memory. At least four different keys
would have to win for White in that orientation. Four legal choices
alone give no assurance that any of them is safe.

The main gap is still finding continuations that work for whole
families of exits. [`finishBook`](SolveChess/Reflect/Combine.lean)
requires both an empty scan and a proof of opening coverage.
The numerical book checks and counts run outside the kernel.

To reproduce the comparison, start with `.lake/guard.tsv` and
`.lake/rush` from the preceding sections. The two output files
partition the compact exits, preserving their original histories.

```sh
lake build combine --wfail
lake env lean -j1 -M2048 -DwarningAsError=true checks/Combine.lean
g++ -std=c++20 -O3 checks/optimize.cpp -o .lake/optimize
.lake/optimize compact .lake/guard.tsv > .lake/compact.tsv
.lake/optimize wide .lake/guard.tsv > .lake/wide.tsv
.lake/rush --solve-exits .lake/wide.tsv > .lake/wide-wins.tsv
.lake/rush --solve-exits .lake/compact.tsv > .lake/compact-wins.tsv
uv run checks/combine.py .lake/guard.tsv .lake/compact.tsv .lake/wide-wins.tsv .lake/compact-wins.tsv .lake/AlternateData.lean
git diff --no-index SolveChess/Reflect/AlternateData.lean .lake/AlternateData.lean
lake exe combine --options 4 .lake/wide.tsv
lake exe combine .lake/compact.tsv .lake/closed.tsv .lake/outstanding.tsv
git diff --no-index .lake/compact-wins.tsv .lake/closed.tsv
uv run checks/lines.py .lake/build/bin/combine .lake/closed.tsv > .lake/played.tsv
.lake/build/bin/combine --play b1c3 e7e5 f2f4 f8b4 e1f2 d8h4 f2e3 h4f4 -- e3d3 '?'
.lake/build/bin/combine --play e2e3 b8c6 e3e4 f7f5 f1b5 e8f7 d1h5 f7e6 h5f5 -- e6d6 '?'
```

#### Can a quiet move beat every sequence of checks?

**Yes, at two opening exits.** Keeping the compact book fixed, we
found two more forced wins. Black in the direct game and White in
the split game can mate within 14 plies in one pair and 10 in
the other. In both pairs, **every strategy
that meets the deadline must make a non-checking move on some line**.
That leaves **23,393 unresolved pairs**. The same two proofs also
work in the wider book, leaving 29,549 of its 29,583 pairs open.
We count the two pairs only once.

| Direct opening, Black wins | Split opening, White wins |
| --- | --- |
| ![White can play Kh3 at clock zero.](docs/boards/quiet-f-direct.svg) | ![Black can play Kh6 at clock zero.](docs/boards/quiet-f-split.svg) |

**14 plies.** After `1.f4 e5 2.Nf3 Bb4 3.Kf2 Bc5+ 4.Kg3 exf4+`,
White can try `5.Kh3`. In the split game the corresponding escape
is `5...Kh6`. After either escape the player facing mate can answer
every check for seven turns, or force the attacker to stop checking
sooner. Allowing one non-check per line suffices to force mate.

| Direct opening, Black wins | Split opening, White wins |
| --- | --- |
| ![White can play Kg3 at clock six.](docs/boards/quiet-d-direct.svg) | ![Black can play Kg6 at clock six.](docs/boards/quiet-d-split.svg) |

**10 plies.** After `1.d4 e5 2.Kd2 Bb4+ 3.Ke3 Qg5+ 4.Kf3 Qf5+`,
White can play `5.Kg3`. Black can play `5...Kg6` in the split game.
These escapes suffice against five consecutive checks. Here is
one way the winning player handles the escape.

| After `5.Kg3 Qg6+ 6.Kf3` | After `5...Kg6 6.Qg3+ Kf6` |
| --- | --- |
| ![Black to move at clock nine. Nf6 gives no check.](docs/boards/quiet-direct.svg) | ![White to move at clock nine. Nf3 gives no check.](docs/boards/quiet-split.svg) |

The knight move leaves **26 legal replies**. The proof covers every
one. Although the king has returned to the same square, the enemy
queen has moved, so this position is new. All six diagrams show
first occurrences with no en passant target. Only Black retains
castling rights on the left and only White on the right.

**How the two proofs fit together.** The [mate search](checks/quiet.cpp)
allows one non-check per path. Its [checked trees](SolveChess/Reflect/QuietData.lean)
cover every legal escape from the two exits. To test whether checks
alone suffice, a [second search](checks/block.cpp) reverses the roles.
For every legal check it supplies one legal escape. The
[defensive trees](SolveChess/Reflect/BlockData.lean) cover 347 and
191 checking branches respectively. [Lean](SolveChess/Reflect/Block.lean)
follows an arbitrary winning strategy against those replies in both
move orders. If the strategy keeps checking, the defender can
answer even the last check before the deadline. This proves the
need for a non-check somewhere. It leaves open the shortest mate
and the possibility of longer wins by checks alone.

**One player per color.** The [combined library](SolveChess/Reflect/Quiet.lean)
contains 343 earlier plans, 32 from the wider book, one separate
counterattack and the two new plans. The [player](SolveChess/Reflect/Ranked.lean)
labels each position with 100 minus the remaining ply budget and
assigns 100 to mate. Four keys have different labels on different
paths. Keeping the largest label lets the player switch proofs
without extending the deadline. Every chosen move and every legal
opposing move strictly increases the label.

The 2,052 entries give 1,934 distinct keys in the direct orientation,
including 646 mates. The same table works after reflection. A win
can start inside the table if the clock is strictly below the label,
the current key has appeared at most twice, and every higher-scoring
key has appeared at most once. The [avoidance theorem](SolveChess/Reflect/Quiet.lean)
therefore rules out these states on **any** line allowed by a
non-losing opponent. For the two new trees, the weaker guarantee
of avoiding defeat holds at any clock and history.

An [independent replay](checks/lines.py) of the two players produced
1,380 lines to mate across all 378 plans, including 366 lines for the
26 solved pairs in the compact book. These counts come from running
the programs. The kernel checks the individual wins and the
conditional reduction to an empty scan. It still needs coverage of
the rest of the opening to prove a draw by this route.

To repeat the checks, use the compact book and outstanding rows
from the previous section.

```sh
lake build combine SolveChess.Reflect.BlockData --wfail
lake env lean -j1 -M2048 -DwarningAsError=true checks/Quiet.lean
g++ -std=c++20 -O3 checks/quiet.cpp -o .lake/quiet
g++ -std=c++20 -O3 checks/block.cpp -o .lake/block
.lake/quiet 7 .lake/outstanding.tsv > .lake/quiet.txt
uv run checks/quiet.py .lake/quiet.txt .lake/QuietData.lean .lake/block .lake/BlockData.lean
git diff --no-index SolveChess/Reflect/QuietData.lean .lake/QuietData.lean
git diff --no-index SolveChess/Reflect/BlockData.lean .lake/BlockData.lean
lake exe combine --quiet .lake/compact.tsv .lake/all-wins.tsv .lake/unresolved.tsv
lake exe combine --quiet .lake/wide.tsv .lake/wide-all.tsv .lake/wide-left.tsv
uv run checks/lines.py .lake/build/bin/combine .lake/all-wins.tsv > .lake/played-all.tsv
uv run checks/lines.py .lake/build/bin/combine --library > .lake/played-library.tsv
```

#### How fast does the combined book grow?

Count distinct position keys in the direct move order, separating
the two kinds of turn. The White column counts every legal attack
from the preceding local rows. The Black column counts the retained
local rows after a reply. Each factor compares that column with
its previous value. Clocks are combined at the earliest requirement.
Independent guards and intermediate return rows are outside this count.

| Move | After White | Growth | After Black | Growth |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 20 | | 20 | |
| 2 | 269 | 13.45x | 263 | 13.15x |
| 3 | 3,000 | 11.15x | 1,982 | 7.54x |
| 4 | 28,088 | 9.36x | 20,485 | 10.34x |
| 5 | 217,091 | 7.73x | partial | |

Of the fifth attacks, 212,808 still needed answers before adding
the 32 independent defenses and 112 returns. These steps leave 99.93%
of those requests open. Sharing replies below changes whose turn it
is. Even after sharing, expanding another full move at the observed
rates would be expensive. This experiment gives no evidence that
repeating the expansion will converge.

[Recount the keys](checks/request_counts.py) with
`uv run checks/request_counts.py .lake` after running
[the family check](checks/family.sh). The manual Lean workflow publishes
`fold-final.tsv` as `paired-requests`. Each row records a minimum
halfmove clock, a tab and the direct move history in UCI notation.
Sort the rows bytewise with LF endings, including the last newline.
The expected SHA-256 is
`71f0247557857bd8c1769eba2843ff3311fa14357e56782fadae1a1a0f219aef`.
This checks the exact requests and their clocks. It supplies no
answers to those requests.

#### Can fifth replies share a continuation?

**Yes. There are 156,806 requests left in this plan.** Start with the
[combined book](#can-we-switch-between-opening-books) and keep the
earlier moves fixed. Some attacks allow different replies that reach
the same position. A single defense there can answer all of them if
it works at the earliest required clock.

| Stage | Black to move after nine plies | White to move after ten plies | Total |
| --- | ---: | ---: | ---: |
| Combined book with returns | 212,664 | 0 | 212,664 |
| Share the destinations of 101,552 replies | 111,112 | 46,343 | 157,455 |
| Reuse answers from the retained positions | 110,470 | 46,340 | 156,810 |
| [Prove four more defenses](checks/loops.md) | 110,466 | 46,340 | **156,806** |

The columns use the direct move order. The [Lean replay](Family.lean)
checks both move orders. The [search](checks/fold.cpp) compares full
keys after grouping by hash. It uses material and short tactical tests
to choose candidate destinations. These tests cannot certify a defense.

The second reduction removes three White turns by checking every
attack, 133 Black turns by borrowing an answer implied by a retained
White turn, and 509 more Black turns through an intermediate reply.
Lean checks all 1,121 local rows and 1,225 borrowed keys. Each borrowed
answer must follow from a retained request at a sufficient clock.
This rules out circular borrowing among the removed requests.

The last four defenses work on their own. The [kernel replay](checks/Loop.lean)
checks every opposing move and allows a reply to lead back to a position
already covered by the same strategy. It gives a non-losing player for
both move orders at every clock and history. The [final check](checks/loops.sh)
removes the four matching requests and leaves every other line intact.
The manual workflow publishes the result as `remaining-requests`.

[Responses.closeAfter](SolveChess/Reflect/Responses.lean) turns a
full-game defense for the final list into a weak solution, given the
checked opening and reductions. The list still needs that defense.
In particular, a White turn can require many more branches than a
Black turn. The change in count measures shared work and says nothing
about how hard the remaining continuations are. Run the final steps of
[the family check](checks/family.sh) to reproduce both reductions.

#### What is left after every sixth attack?

We can now [ask for a defense at Black turns only](checks/sixth.md).
Keep the 110,466 Black turns and play all 1,301,268 legal attacks at
the 46,340 White turns. When positions coincide, use the earliest
required clock. Ten keys occur after both nine and eleven plies.

| Stage | Distinct requests, Black to move |
| --- | ---: |
| Expand the mixed list, including the original Black turns | 985,227 |
| Remove 4,961 independent mating continuations | 980,266 |
| Check 3,029 replies that return to the retained White turns | **977,237** |

The [reduction](SolveChess/Reflect/Sixth.lean) recovers a defense of
the mixed list given a defense of these requests. It permits returns
only after a simultaneous check of every attack. The full count comes
from [compiled Lean](Sixth.lean) and an [independent replay](checks/sixth_audit.py).
The kernel separately checks [two pairs](SolveChess/Reflect/SixthData.lean)
where we can preserve the exact value with a single move.

One quiet reply [forces mate in two](checks/sixth.md#why-the-pawn-moves-first)
where seven checks fail to do so. Searching for checks alone misses
that defense. The larger open issue is the number of positions still
requiring an answer even after these wins and transpositions.

#### Which defenses can we reuse?

Keep the replies fixed and [compare the rights on each board](checks/reuse.md).
An answer against extra White castling rights also works when those
rights are lost. Black may ignore an en passant option if the other
position supplies a real reply and every possible reply transfers.
These implications require a full-game defense at a sufficient clock.

| Further reduction | Distinct requests left |
| --- | ---: |
| Starting list after the sixth attack | 977,237 |
| Remove 151 independent defenses, including 11 forced wins | 977,086 |
| Transfer 9,385 requests to retained positions | 967,701 |
| Check all 9,058 attacks after 890 more replies | **966,811** |

The [kernel proofs](checks/reuse_proof.py) cover the 151 pairs and
the [general reduction](SolveChess/Reflect/Reuse.lean) separates the
remaining assumptions. The other 10,275 cases depend on answers
still outstanding. The list is much larger than the
156,806 mixed requests before expansion. We need a defense that
applies to many distinct boards before expanding another whole turn.

#### Can one defense cover many boards?

**Yes, when we can prove the other pieces cannot interrupt a sequence
of checks.** The [queen and bishop example](checks/cage.md) covers
585,349 distinct placements of all 32 pieces, each replayed in both
opening orders. The kernel checks one rule for the whole family.
A second rule allows two king escapes and gives a different answer
to each.

These rules recover 13 of the 151 independent defenses above. They
miss all 966,811 requests left after transfers. A useful next test
for these rules is to group the misses by which piece interferes
and look for a reply that works for a whole group.

#### Can a move without check force a win?

[Searching the remaining list for mating threats](checks/threats.md)
settled 40 requests while keeping the opening replies fixed.
Each has an independent full-game defense in both move orders.
On 29 pairs a common player for each color can also force mate.
The proofs include the move entering the attack.

| Result | Pairs | Remaining requests |
| --- | ---: | ---: |
| After transfers | | 966,811 |
| Force mate within 9, 11 or 13 plies | 29 | 966,782 |
| Cover every reply with a defense that can return to an earlier key | 11 | **966,771** |

The [score extension](SolveChess/Reflect/Advance.lean) lets a player
use the strongest available continuation one move earlier. To go
further, look for attacks that can end in another checked tree
instead of requiring a fresh mate proof in every branch. Test the
opponent's full reply list and the clock before any reset.

#### Can a longer line reach another defense?

**Yes. The [longer search](checks/bridges.md) leaves 959,683
requests.** It first settles 12 more pairs by forcing mate within
21 plies, including the first move. That leaves 966,759. The
next step derives 7,076 answers from retained requests. A single
return can run through several intermediate positions or join a
second return. Every opposing move at every intermediate position
needs a continuation.

These reductions keep every opening choice fixed. A useful next
test is to search for forced losses among the retained requests.
Even one such proof would rule out defending this entire list.
It would identify an earlier choice to reconsider while leaving
the value of the initial position open.

#### Can one mating plan work on several boards?

**Yes. [Rechecking the same ideas](checks/guided.md) gives 47
more forced wins and leaves 959,636 requests.** Forty starts
supplied hints. Seven others could reuse those hints after
recomputing the legal moves. The longest deadline is 25 plies,
including the first move. The same scores give a full-game
defense at arbitrary clocks and histories.

We also looked for a forced loss. On [one remaining pair](checks/guided.md#a-remaining-line-that-permits-promotion),
the opponent can promote while keeping the original queen after
every one of 30 legal defenses. The strategy that chose the
opening moves must still meet its guarantee after any of the four
promotions. A second queen alone does not settle the result.

A narrower test is to examine the 30 choices individually. One
non-losing defense must cover every opposing move, including all
four promotions. To rule out this opening line it would suffice to
prove a win for the opponent after one promotion per choice. If
that succeeds, change an earlier reply and count the requests
avoided by that change separately from the ones proved here.

#### Can checks force different lines back together?

**Yes. The [shared continuations](checks/converge.md) leave
958,862 requests.** Two pairs have wins within 23 plies. In a
third pair, a defender can repeat checks or mate if the opposing
king deviates. All three defenses work independently.

For 1,316 other starts, the defender can give a sequence of checks
with one remaining route. The proof covers every other reply with
a forced mate. Grouping the routes by their destination yields
590 new requests, all still asking for a defense. The largest
group has 15 pairs reaching one key at two different clocks.
The earlier clock covers both. Within the group the opponent can
preserve the game value by interposing a queen at the final check.

Allowing up to three surviving replies reduces a further 128 pairs
to 83 targets. A check with two replies can save work even if
no other check has exactly those two replies. Each destination
can be shared with a different group of starts.

At this stage all 673 targets require full-game defenses. A useful
test is to search the most shared targets for a forced win
by the opponent. A loss there would refute the proposed route.
Try a different check or retain the original request in that case.

#### When must a winning player stop checking?

**[Five more paired wins](checks/allowance.md) leave 958,857 requests.**
They come from outside the 673 shared targets. Each has a win in
at most 17 plies in both opening orders. We can also defend each
start at any clock and history, where an earlier draw may prevent
the win.

One pair shows why a search that only adds more checks can miss
a short win. Checks alone cannot force a win at any depth. Allow one
non-check on each line and the best guaranteed deadline is exactly
17 plies. A strategy with up to three non-checks wins within 15.
These deadlines count moves by both sides, starting with the
attacker. Only the attacker's moves spend the allowance.

For future searches, keep the mating deadline and the number of
non-checks separate. The defensive trees give concrete replies to
every affordable attack. Try adding a non-check where those replies
stop the attack, then check every continuation of the new move.
Surviving a limited attack gives no full-game defense by itself.

#### Can we check one book from the first move?

**[One replay covers all 20 first moves](checks/rejoin.md) and
leaves 940,081 pairs.** The first step kept the book fixed. We
searched earlier lines for ways to respond to every attack and
return to the list at a sufficient clock. That removes 17,536
conditional requests, including 15 of the 673 shared targets.
Only 452 of the first replies give check.

The second step chose replies afresh, including moves inside
previously checked cycles. This avoids 1,240 more requests,
including two shared targets. The new plan and the list of
candidate defenses are enough to check the opening directly.
There is no need to reconstruct each intermediate reduction.

Each retained pair passes both history checks. The [conditional
theorem](SolveChess/Reflect/Rejoin.lean) lets us solve one pair at
a time. For each one, a full-game defense in either move order
would suffice. A loss on one route would give us a reason to
change the book. It would leave the value of the opening open.

Withholding all 656 remaining shared targets from the search costs
coverage of all 20 first moves. Withholding [just one of them](checks/rejoin.md#which-shared-defense-should-we-try-first)
costs 13. That makes this pair a good first test for a full-game
defense. The dependency count applies only to the pool of moves
we searched. A new continuation could bypass the pair.

#### Can a player keep checking to secure a draw?

**[The opponent can force three moves without check in 11 plies](checks/compel.md)**
in either order at that shared target. This applies even to a
strategy that aims only to avoid losing. The kernel checks the
general implication and the first forced non-check. Compiled Lean
and python-chess check the two larger trees as well.

Adding 107,911 candidate replies and choosing the book again avoids
17 shared targets and 121 other pairs. The replay leaves **939,943
pairs**. We still need the target that affects 13 first moves.
Try the central pawn push there and classify every reply. Look
for returns to the book, perpetual checks and mating threats. Any
remaining escapes need a full-game defense or a change of plan.

#### Can we avoid the forced promotion?

**[Two knight captures avoid the only request with an unavoidable
promotion on the next move.](checks/intercept.md)** First we kept
the book fixed and looked for attacks that led to the same missing
continuation. We replaced 579 requests with 280 shared targets.
That leaves 939,644 pairs, including the promotion threat.

Two different lines lead to that threat. Capturing the pawn one
turn earlier on both lines removes seven requests and adds 46.
The kernel checks that two of the 48 replies to the captures
allow immediate mate. For every other reply we can choose which
order to defend. The new book leaves 939,683 pairs. At each one
the defender has a legal move that prevents the opponent from
promoting on the next turn.

Neither list has a known full-game defense. The smaller list could
still work if we can allow the promotion.

#### What survives a longer tactical test?

**[All 937,308 remaining pairs pass a three-turn promotion test.](checks/third.md)**
The test leaves the full-game value of every request open.
There are three different reasons the count changed.

1. We proved [16 more wins](checks/nets.md) with the book fixed.
   This left 939,667 requests. Changing replies avoided another
   2,779. That gave [two minimum lists](checks/minimum.md) for
   that pool of candidates.
2. [Twelve requests](checks/shared.md) had the greatest effect on
   the number of first moves the book could cover. We chose
   [a reply for each](checks/advance.md). Of 387 attacks, four
   shared a continuation and 26 allowed a forced win. Replacing
   twelve requests with 357 raised the count to 937,233.
3. [Eleven pairs](checks/delay.md) forced promotion within two
   opposing turns. [One more](checks/third.md) let the defender
   delay for two turns but forced promotion on the third. Earlier
   captures avoid these twelve pairs at a net cost of 75 requests.
   They preserve the 26 wins.

We [tried all 11,318 legal replies](checks/third.md#can-the-deeper-replies-return-to-the-book)
at the 357 continuations. None returned to the retained book with
every opposing response covered. Thirteen checks from eleven
requests each leave one response uncovered. We tested all 16
legal responses to those checks. Three allow immediate mate for
the defender. Every check still has a response we have yet to
cover. The eleven requests remain open.

#### Which wins survive a different history?

**[We proved 31 more wins](checks/branches.md) in both opening
orders.** These came from the earlier part of the same book.
With every opening reply held fixed, 937,308 requests fell to
937,277. The longest checked plan takes at most 35 plies.

After a pawn move or capture we can [discard the earlier
history](HISTORY.md#how-much-of-a-reachable-history-can-matter).
That makes 26 of the 31 mate deadlines reusable on any ongoing
visit to the same key in a legal game. The other five first moves
allow a draw claim from clock 98.

Across seven collections, [one shared player](checks/branches.md#what-can-one-player-reuse-across-all-seven-collections)
now covers 172 mating trees in both orders. For a winning position
where the opponent can only reset the clock, an immediate claim
is the last obstacle to reusing a deadline. Checkmate takes precedence.

We [searched for returns](checks/branches.md#can-another-request-enter-these-defenses)
to 260,967 keys from seven collections. Across 32,472,329 legal replies
none entered a known defense immediately or covered every opposing
response using at least one of those keys and the remaining book.
Even ignoring castling and en passant rights gave no candidates.

#### Can one script win on different boards?

**[Two scripts win from nine pairs of starting positions](checks/scripts.md).**
After entry, the opponent's moves alone determine the next move.
One script covers five pairs within 15 plies. A second covers four
within 19. They work even when the opponent has different legal
replies on different boards. Both start with a pawn move, so every
reachable ongoing visit to each key keeps its mate deadline.

With 28 more individual wins, the unchanged book needed 937,240
defenses. To reproduce all 37 recorded plans takes exactly 30 scripts.
We found 30 plans that disagree pairwise after some common sequence
of opponent moves. Choosing other winning moves could reduce that number.

In the direct order, White's king had reached at least the fourth
rank in 321 requests. We closed 36 of them.
[Neither script worked unchanged on the other 285](checks/scripts.md#do-these-scripts-work-on-new-boards).
For 114, at least one script still works up to the first missing
instruction on each branch. Seven pairs had only two missing branches.

#### Can checks bring play back into the book?

**[We reduced 65 more requests to other requests on the list](checks/chains.md).**
This leaves **937,175 pairs** to defend. We kept the opening replies
fixed and let each continuation use both previously checked mating
plans and returns to the book. The 65 reductions depend on 308,565
retained requests. Two of the 65 concern advanced kings.

For the 114 partial matches, we tried adding a check that mates on
at least one board and leaves at most one reply on every other board
where the script would play it. This leaves a single missing answer
in three of the seven pairs above. For each pair, Lean proves that
the chosen pawn move works on every reachable, ongoing arrival
exactly when that one escape can be defended in either opening order.
All three pairs remain open.

#### Can the same move cover the three escapes?

**[One queen move leads to 66 forced mates in 90 branches](checks/follow_up.md).**
The other 24 branches leave 23 distinct requests. Lean proves that
two players, one per color, can make the prescribed moves on all
three lines and avoid losing exactly when each request admits a
defense in either order. Adding the mating paths to the fixed book
gave no further returns. We keep the 937,175 requests.

**Next, look for a defense that can play at least two more moves
without check.** From each of the 24 histories, the opponent can
force this within 17 plies on some line. Start with the shared
request, where a single defense would cover both pawn orders.
Check every reply to any proposed moves, looking for a return
to the book or a verified perpetual.

#### What if several routes reach the same position?

**[Changing whole groups of replies and proving 56 more wins left
927,653 pairs](checks/redirect.md).** A position can remain reachable
even if we change one of the moves leading to it. In a small example,
changing one move adds three requests. Changing both saves 35.

In the full opening, changing fifth replies avoids 15,840 old
requests and introduces 6,374 new ones. We replayed every attack,
then held the opening fixed and proved 56 wins among the new
requests in both orders. Six use the same three-ply plan. Lean
proves it works on any reachable arrival at the same key with
clock zero, even though the first move does not reset the clock.

**Next, look for groups that share a defense after the first
check.** Group the remaining requests by the legal replies to
the check. Test whether a single continuation works across
different boards at their actual clocks. Count any uncovered
replies as new requests and compare the total against keeping
the original group.

#### Can we switch between opening books?

**Yes. Combining the books and checking returns left 212,664 requests before sharing fifth replies.**
Each request asks for a way to avoid losing against every legal
continuation at a specified clock. A complete answer to this list
would give both players a drawing strategy. We do not know whether
all the requests admit such an answer.

| Search stage | Outstanding fifth attacks |
| --- | ---: |
| [Earlier smaller book](#can-a-fifth-reply-return-to-the-book) | 290,170 |
| New book favoring checks, with returns to its own rows | 216,395 |
| Allow replies from all three books with the same independent guards | 212,808 |
| Add ten forced mates, 22 other defenses and 112 returns | **212,664** |

The first three rows use different replies. The last step keeps
the opening fixed. Of the earlier 290,170
requests, 81,900 survive at the same position key. Of those,
69,421 have unchanged clocks, 8,523 need an earlier clock and
3,956 allow a later one. The new list also contains 130,764
keys absent from the old one. We count the other 208,270 old
requests as avoided. None had an immediate answer in the
independent guards tested by the [comparison](checks/family.py).

**What closed on the fixed graph?** The [mate search](checks/quiet.cpp)
found ten wins with deadlines of three to eight defensive moves.
It allows one non-check on each line. The [cycle search](checks/circuit.cpp)
found 22 more defenses using 80 positions after defensive moves.
The [loop proof](checks/FamilyExport.lean) checks 187 keys across
both turns, including 26 attacks whose answers return to previous
positions. These 32 defenses stand on their own. The other 112
requests return to the book through [intermediate positions](checks/returns.cpp)
and still depend on the remaining requests.

**Choose replies by what comes next.** A fourth reply that answers
several attacks may still leave White many fifth moves. We started
with the earlier material-filtered book and built two alternatives.
[One search](checks/cover.cpp) changes fourth replies to reduce the
number of distinct fifth attacks. [The other](checks/joint.cpp)
also changes third replies, favoring lines where a check limits
the next choice. The number of exits after four replies actually
*increases* from 20,161 to 20,749 and 23,795. All three counts
include the two known checking defenses. Lean reruns
`Develop.check` on the alternatives. The search scores and the
material filter have no role in the proof.

**Switch only when the new line is covered.** The
[combined search](checks/family.cpp) tries removing one fifth-move
request at a time. When a defender runs out of replies, every
position that admits that attack loses support. We follow those
dependencies backwards and undo the deletion if any of the 20
opening roots loses support. The order matters. We have no proof
that the final list is the smallest possible.

The [Lean replay](Family.lean) starts over from legal moves. It
checks 7,656 independently closed positions at clock zero and
22,750 local positions after defensive moves, including 20,485
fourth replies. At every local attacker turn all moves must be
covered. A local defender turn needs one legal reply. The 103
extra intermediate positions are checked under the same rules.
In total the final graph has 34,053 local defender turns.
No branch may concede an attacker mate.

**Clocks and histories.** One request can cover several visits
to the same key. It must cover the earliest clock that still
depends on it. Removing lines allows 9,520 later clocks. At 52
keys an earlier stage of the book can reach the same position,
so we kept an original fourth-reply history as a witness. A
witness can be outside the selected graph. We replay both move
orders of every request and require matching clocks, matching
keys after reflection, and a first occurrence in each history.

**One independent win.** In the first diagram Black can force mate
with `5...d5`. In the second, White can do the
same with `6.d4`. Both moves reset the clock to zero. The push by
Black protects the pawn on e4 and clears the queen's path to d6.

| Direct history, Black to move | Split history, White to move |
| --- | --- |
| ![Black can play d5 at clock one.](docs/boards/family-push.svg) | ![White can play d4 at clock one.](docs/boards/family-split.svg) |

The [kernel proof](SolveChess/Reflect/FamilyExample.lean) gives
a winning strategy within five plies from either diagram. For
example, after the push, most White replies allow the bishop to
mate on d6. The tree includes every escape.

**What would finish the proof?** [`Responses.close`](SolveChess/Reflect/Responses.lean)
accepts a full-game bound covering the remaining requests.
`Responses.closePairs` also permits a different choice of history
for each request that the bound misses. A strategy avoiding defeat
for Black in the direct game or White in the reflected game suffices.
This second construction uses the exact reference cutoff and may be
expensive to play. A finite search with unresolved leaves gives no
such bound.

[Reproduce the comparison](checks/family.sh) in the manual
`finish` job after [the earlier return search](checks/returns.sh).
The large graph is checked by the compiled Lean evaluator and an
[independent replay](checks/family.py). The general theorems and
the generated mating trees are checked in Lean's kernel.

#### Can a fifth reply return to the book?

**Yes. The earlier smaller plan needed 290,170 continuations.**
It is enough to answer either book in full. The two lists overlap
at 284,250 keys and contain 299,858 distinct keys between them.
We kept all the fourth-move exits and their clocks.

| Revised book | After the first 24 threats | Direct returns | Through a helper | Separate defenses | Overlap with returns | Still needed |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Smaller | 294,408 | 4,032 | 197 | 10 | 1 | **290,170** |
| Material filter | 298,123 | 3,993 | 183 | 10 | 1 | **293,938** |

**How a reply can save work.** The two lines below start with
`1.Na3 e5 2.g4 Bb4 3.Bg2 Qh4`. In the longer line Black captures
the pawn on g5. On the next move the queen can return to g4.

| After `4.g5 Qxg5 5.Kf1` | After `5...Qg4` | After `4.Kf1 Qxg4` instead |
| --- | --- | --- |
| ![Black can move the queen from g5 to g4 at clock 1.](docs/boards/return-queen.svg) | ![White to move at clock 2 after the queen retreats.](docs/boards/return-later.svg) | ![White to move at clock 0 after the queen captures.](docs/boards/return-earlier.svg) |

Both destinations are first occurrences with the same repetition
key. The shorter line already asks for a defense at clock zero.
That covers clock two as well. A defense that only works at clock
two could not justify the capture on the shorter line.

**Why a loop cannot hide a loss.** We put both players' turns in
one table. On White's turn we check every legal attack. On Black's
turn we check that at least one legal reply works. An edge must
reach a local row at a sufficient clock, an existing full-game
defense or a listed request. No edge can allow White to mate.
For the extra intermediate positions, every possible attack has
to pass the same check. This costs 189 extra rows in the smaller
plan and 175 in the other.

The [Lean proof](SolveChess/Reflect/Responses.lean) establishes
all the local bounds together. `Responses.close` turns answers
to the remaining requests into players for both colors, using
the [split pawn move](#can-one-defense-cover-both-colors).
`Responses.decisive` gives a test in the other direction. If chess
has a winner, each checked book must contain a remaining request
where White wins on the direct history and Black wins on the
reflected history. The witness may differ between books.
Finding a winning attack on one book would refute that proposed
defense. The opening could still be drawn.

**Ten defenses stand on their own.** From [ten fifth-move
positions](checks/return_seeds.txt) a [separate search](checks/circuit.cpp)
found 698 positions after defensive replies. The
[closed-table check](SolveChess/Reflect/Protected.lean) verifies
them at clock zero with no outside requests. One of the ten keys
also had a conditional return in each book.

![Black can play Nc6 without giving check. White's king is on c4, the clock is 3 and neither side has visited this key before.](docs/boards/return-knight.svg)

After `1.d4 e5 2.Kd2 Bb4+ 3.Kd3 e4+ 4.Kc4 Qe7 5.Nd2`,
`5...Nc6` wins without giving check on that turn. The proof allows at most
seven moves by Black, including the knight move. This
is one of eight forced mates among the ten defenses. For the other
two we have a draw or better.

**What is still open.** Every one of the 19,089 unsolved exits in
the smaller book and 19,537 in the other still has an attack on
the remaining list. In 176 and 208 exits respectively, exactly
one attack is on the list. Other attacks may rely on a conditional
return. Proving one more reply does not necessarily settle that
whole exit independently.

**Verification.** The general theorems are kernel checked.
[Compiled Lean](Responses.lean) checks both large graphs, the
ten independent defenses and both histories at the minimum clock
for each remaining key. [Python](checks/returns.py) independently
replays the moves and the clock comparisons. These large tables
have not been reduced in the kernel. The [tests](checks/Escape.lean)
include a loop with a missing escape and an insufficient clock.

After the [checking run](#can-checks-alone-answer-every-fifth-move),
use the same Python environment with `chess==1.11.2`.

```sh
g++ -std=c++20 -O3 checks/returns.cpp -o .lake/returns
g++ -std=c++20 -O3 checks/circuit.cpp -o .lake/circuit
lake build responses --wfail
lake env lean -j1 -M2048 -DwarningAsError=true checks/Escape.lean
bash checks/returns.sh python3
```

#### Can checks alone answer every fifth move?

**No. All 19,901 remaining exits admit an attack that breaks a run
of checks by the defender's seventh turn.** This holds for both
move orders. The proof lets the checking side keep playing through
draw claims. In the actual game, a strategy that forces a win must
make a non-check on some legal line. The defender could still draw
or win by other means.

After the [first refutations](#can-we-rule-out-attacks-before-solving-an-exit),
the two books together have **304,207 distinct requests** on the
defender's turn. We classified every one.

| What the defender can do | Distinct keys |
| --- | ---: |
| Force mate with the supplied checking tree | 8 |
| Keep checking until mate or a return to an earlier key | 95 |
| Opponent can break every run of checks | 304,104 |

The first two rows count the supplied plans. A return proves a
draw or better and leaves open whether the defender can force mate.
The [checking trees](checks/check_runs.tsv) supply 103 defenses.
The prior library could already defend 43 of those keys at clock
zero. That adds **60** to its coverage.

**Why there is no depth loophole.** A [checking plan](SolveChess/Reflect/CircuitSound.lean)
has to give a legal check after every escape. Each branch ends in
mate or returns to an earlier key with the same legal moves. A
[finite escape tree](SolveChess/Reflect/CheckRun.lean) works in the
opposite direction. It answers *every* check, down to positions
where no legal check remains. Running out of depth fails the test.
The two witnesses cannot both succeed at the same key. Nothing in
the escape proof limits how long the eventual win might take.

**A win that requires a non-check.** These are first occurrences
at clock zero. The double pawn push set a target on g3 or g6.
Neither side has a legal en passant capture.

| Direct after `1.Nf3 e5 2.Nxe5 Bb4 3.Ng4 Qh4 4.Nf6+ Nxf6 5.g4` | Split after `1.e3 Nf6 2.e4 Nxe4 3.Bb5 Ng5 4.Qh5 Nf3+ 5.Nxf3 g5` |
| --- | --- |
| ![Black can capture g4 with the knight.](docs/boards/run-threat.svg) | ![White can capture g5 with the knight.](docs/boards/run-threat-split.svg) |

Black has two checks, `Qxf2+` and `Bxd2+`. White can answer them
with `Kxf2` and `Qxd2` respectively and break the run by the fourth
checking turn. Instead Black can win with the knight.

| After `5...Nxg4` | After `6.Nxg5` |
| --- | --- |
| ![White to move at clock zero, first occurrence.](docs/boards/run-knight.svg) | ![Black to move at clock zero, first occurrence.](docs/boards/run-knight-split.svg) |

The knight protects the square where the queen gives mate. Every
one of White's 13 replies allows `Qxf2#`. In the split line every
Black reply allows `Qxf7#`. The [search allowing a non-check](checks/quiet.cpp)
finds **24 forced wins** among the 304,104 escape keys. Each proof
starts at the same history as its escape proof. One non-check per
line suffices and every winning strategy has to use a non-check on
at least one line. The [knight example](checks/CheckRun.lean) also
runs in the regular test suite. The Lean player reached mate in all
782 lines across both colors in the independent replay.

**What remains.** No opening reply changed. All requests retain
the earliest clock required in their book. The 24 wins occur in
both books. A shared key can cover more than one attack.

| Revised plan | Requests before | After checking plans | After the 24 wins | Exits still open |
| --- | ---: | ---: | ---: | ---: |
| Smaller | 294,535 | 294,432 | 294,408 | 19,089 |
| Material filter | 298,249 | 298,147 | 298,123 | 19,537 |

Before testing returns the union needs **304,080** replies. None can be won by
giving only checks against every legal response. A useful next
search is for threats that force the opponent to spend a move
defending. A position can also be safe without forcing mate.

**Cross-check against the original books.** We also froze the
books *before* the sharing step. [Compiled Lean](Responses.lean)
checked the two move orders and their clocks. After merging the
fifth-move defenses it tried each remaining row against the
combined bound and any rows accepted earlier in that pass.

| Original book | Original guards | Earlier circuits | Merge fifth replies | Try each row |
| --- | ---: | ---: | ---: | ---: |
| Smaller | 19,794 | 19,792 | 19,792 | 19,792 |
| Material filter | 20,161 | 20,159 | 20,159 | 20,159 |

The same [two checking defenses](#can-repeated-checks-close-an-opening-exit)
explain the entire reduction. No exit was avoided. Separately,
adding the two-pawn libraries from Duel and PR 14 at `938174a` to
the original guards covered zero exits in either book. The two-pawn
trial used the external certificates and is separate from the
reproduction below.

**Two ways to explore the certificates.** The arrows in this pair
show the first checks of a plan with returns. Both positions are
first occurrences at clock one.

| After `1.e3 e5 2.Ke2 Bb4 3.e4 Nc6 4.Kd3 d5 5.Ne2` | After `1.e3 e6 2.e4 Ke7 3.Bb5 e5 4.Nc3 Kd6 5.d4 Ne7` |
| --- | --- |
| ![Black can start with dxe4+.](docs/boards/run-start.svg) | ![White can start with dxe5+.](docs/boards/run-start-split.svg) |

The longest escape certificate cuts off checks by turn 17. This
is a verified upper bound. Both keys below are first occurrences
at clock four. No claim about the shortest escape is needed.

| After `1.e4 e5 2.Ke2 Nc6 3.b3 Bb4 4.Ke3 Nf6 5.Be2` | After `1.e3 e5 2.e4 Ke7 3.Nc3 b6 4.Bb5 Ke6 5.Nf3 Be7` |
| --- | --- |
| ![Black can start with any of four checks.](docs/boards/run-escape.svg) | ![White can start with any of four checks.](docs/boards/run-escape-split.svg) |

**Verification.** The kernel checks the general theorems and
[generated proofs](checks/check_run.py) for the 103 defenses, eight
mate strategies and 24 wins with their escape trees. The large
partition uses [compiled Lean](Responses.lean) and an independent
[python-chess replay](checks/check_escapes.py). The opening still
needs a proof of every remaining continuation and kernel replay
of the large tables.

Start with the response files generated in the next section and
the `.lake/quiet` executable. The script takes the path to a Python
interpreter with chess 1.11.2. It includes all 26 kernel batches.

```sh
lake build responses --wfail
lake env lean -j1 -M2048 -DwarningAsError=true checks/CheckRun.lean
g++ -std=c++20 -O3 -Wall -Wextra -Werror checks/check_run.cpp -o .lake/check_run
bash checks/check_run.sh python3
exe=.lake/build/bin/responses
"$exe" checks/check_runs.tsv --run e2e3 e7e5 e1e2 f8b4 e3e4 b8c6 e2d3 d7d5 g1e2 -- '?'
"$exe" checks/check_runs.tsv --run e2e3 e7e6 e3e4 e8e7 f1b5 e6e5 b1c3 e7d6 d2d4 g8e7 -- '?'
"$exe" .lake/escape.txt --fixed checks/check_runs.tsv .lake/threats.txt .lake/queen .lake/queen-material
```

#### Can we rule out attacks before solving an exit?

**We can discard 1,754 fifth moves across 953 positions.** Every one
lets the other side force checkmate in at most six replies. The
[search](checks/escape.cpp) restricted the counterattacker to checks.
The side trying to escape could make any legal move. A failed search
leaves the move open.

The two [revised plans](#can-two-exits-share-a-defense-after-the-attack)
together require 19,901 different pairs. The search examined 485,530
legal fifth moves. Different histories can lead to the same position.
The refutations cover **1,494 distinct repetition keys** after the
attack. Of these, 34 already had a defense at clock zero in the
combined library through the checking circuits. This adds **1,460
keys** to that coverage. No entire exit closed in this pass.

**At 18 exits we can keep a single legal move without changing the
game value.** Seventeen occur in both plans. The eighteenth occurs
only in the material-filtered plan. In both colors, [Lean proves](SolveChess/Reflect/EscapeData.lean)
that the parent and retained child are reachable and that one has a
given value exactly when the other does. This includes the possibility
that every move loses.

Consider `1.d4 e5 2.Kd2 Bb4+ 3.Kd3 e4+ 4.Ke3 Qg5+`. White has two
choices. The right-hand game reverses the colors after splitting the
e-pawn move over two turns. Both clocks read two.

| White can block with 5.f4 | Black can block with 5...f5 |
| --- | --- |
| ![White in check, only Black has castling rights](docs/boards/escape-f4.svg) | ![Black in check, only White has castling rights](docs/boards/escape-f5.svg) |

What happens if the king takes the pawn instead? The d-pawn check
starts a forced mate in at most three moves by the counterattacker.
Every escape leads to mate. The player has to choose the right
follow-up depending on which way the king runs.

| After 5.Kxe4, Black plays 5...d5+ | After 5...Kxe5, White plays 6.d4+ |
| --- | --- |
| ![Black to play d5 with check](docs/boards/escape-check.svg) | ![White to play d4 with check](docs/boards/escape-check-split.svg) |

That leaves the pawn block as a value-preserving move. Both blocks
reset the clock. The target on f3 or f6 matters here because the
e-pawn can legally capture en passant with check. These are first
occurrences, and after the block the player on move has **48 legal
replies**. The arrows show one possibility. Whether a reply forces
mate remains open.

| After 5.f4, Black can play 5...exf3+ | After 5...f5, White can play 6.exf6+ |
| --- | --- |
| ![Black can take en passant on f3](docs/boards/escape-ep.svg) | ![White can take en passant on f6](docs/boards/escape-ep-split.svg) |

**What remains to prove.** We can ask for a defense at an exit or
ask separately for a reply after each remaining attack. The second
method gives the defender a choice of moves. When attacks transpose,
the earliest clock is sufficient for all of them.

| Revised plan | Open exits | Legal attacks | Refuted moves | Refuted keys | Remaining keys | Of these, reached at different clocks |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Smaller | 19,089 | 469,053 | 1,723 | 1,470 | 294,535 | 69,093 |
| Material filter | 19,537 | 475,883 | 1,673 | 1,443 | 298,249 | 70,683 |

Each row in the final request file contains the required halfmove
clock and a legal direct history reaching the key at that clock.
The numbers count the keys left after this particular set of
refutations. They are neither a lower bound on the size of a proof
nor evidence that all these positions can be defended.

The [response theorem](SolveChess/Reflect/Responses.lean) checks
every legal move at each open exit and requires that the move does
not deliver mate. The checked library or a request at an adequate
clock must cover the result. A valid full-game defense for the
requests then restores the original exit bounds. `Responses.finish`
connects those bounds to both players from the opening.

The [value theorem](SolveChess/Reflect/Escape.lean) uses the actual
histories. It checks that no repetition key occurs twice before or
after any of the choices, and that the clock is below 99 before
the move. The opponent's win on every discarded move rules out
winning by playing one. It also means the opponent can force a
win from the parent whenever they can force one after the retained
move. Determinacy gives the same equivalence for a draw.

**Verification.** Lean's kernel checked the 1,754 counterattack
trees in 49 generated batches. The 18 reductions use 28 of those
trees and have a separate kernel replay. The opening tables and
the counts above use compiled checks. The [independent replay](checks/lines.py)
played both colors to mate along all 3,854 lines against the Lean
players. The [clock audit](checks/responses.py) regenerated the keys
and checked the minimum clock on every remaining row.

Generate both revised plans as described below. The final loop
replays all batches and can take several minutes.

```sh
lake build responses SolveChess.Reflect.EscapeData --wfail
g++ -std=c++20 -O3 checks/escape.cpp -o .lake/escape
sort -u .lake/queen-revised.tsv .lake/queen-material-revised.tsv > .lake/pending-union.tsv
.lake/escape .lake/pending-union.tsv > .lake/escape.txt
uv run checks/escape.py .lake
diff -u SolveChess/Reflect/EscapeData.lean .lake/EscapeData.lean
lake env lean -j1 -M2048 -DwarningAsError=true checks/Escape.lean
exe=.lake/build/bin/responses
"$exe" .lake/escape.txt .lake/queen .lake/queen-material
uv run checks/responses.py .lake
uv run checks/lines.py "$exe" --library --responses .lake/escape.txt > .lake/escape-games.tsv
"$exe" .lake/escape.txt --play d2d4 e7e5 e1d2 f8b4 d2d3 e5e4 d3e3 d8g5 e3e4 -- '?' e4d3 '?' e2e4 '?'
for batch in .lake/escape-proof/Batch*.lean; do
  lake env lean -j1 -M1550 -DwarningAsError=true "$batch" || exit 1
done
```

#### Can two exits share a defense after the attack?

**A defense for 19,089 more pairs would suffice to solve the opening.**
This is a sufficient set of proof obligations. We do not know whether
every one of them has a defense. The [checking circuits](#can-repeated-checks-close-an-opening-exit)
already cover two pairs in each book. Start from the remaining pairs
and try two separate reductions.

As a control, we merged the [two-pawn defenses](#can-two-opening-defenses-share-their-proofs)
from Duel and PR 14 with the original guards. Across the union of
the two timed books, all 20,523 exits remained open at their actual
clocks. The checking circuits then cover two shared exits. The
reductions below use the remaining positions as potential sources
of replies.

| Book | Starting pairs | Plan | Derived from other rows | Bypassed | Still needed |
| --- | ---: | --- | ---: | ---: | ---: |
| Smaller | 19,792 | Fixed | 49 | 0 | **19,743** |
| Smaller | 19,792 | Revised | 35 | 668 | **19,089** |
| Material filter | 20,159 | Fixed | 42 | 0 | **20,117** |
| Material filter | 20,159 | Revised | 28 | 594 | **19,537** |

The fixed plan keeps the clock requirement on **every** original
position. The revised plan can change the earlier replies. In the
smaller book it drops 228 earlier rows and checks 50 new ones. The
corresponding numbers with the material filter are 202 and 33. A
bypassed position has no new proof of safety. A derived position
still depends on the remaining defenses. The two plans start from
the same book, so their savings cannot be added.

**Why a reply can serve twice.** Consider the two checks below.
White has just one legal move in each case. The clock is two.

| After 1.a3 e5 2.b4 Nc6 3.f3 Bxb4 4.Bb2 Qh4+ | After 1.a3 e5 2.b4 Nc6 3.f4 Bxb4 4.Bb2 Qh4+ |
| --- | --- |
| ![Only 5.g3 blocks the check with the pawn on f3](docs/boards/share-f3.svg) | ![Only 5.g3 blocks the check with the pawn on f4](docs/boards/share-f4.svg) |

Now take a different route. White can play either pawn move below
from the same independent exit, which has clock zero.

| After 1.a3 e5 2.b4 Nc6 3.Bb2 Qh4 4.g3 Bxb4 |
| --- |
| ![White can play f3 or the indicated f4, or take the queen](docs/boards/share-source.svg) |

The defender needs an answer to **all 22** legal moves here, including
5.gxh4, which takes the queen. This makes the exit a risky assumption.
The material filter rejects it. But if the defense exists, its replies
to 5.f3 and 5.f4 also answer the forced blocks above.

| After the forced 5.g3 with the pawn on f4 | After 5.f4 from the independent exit |
| --- | --- |
| ![Black to move, clock zero, no en passant target](docs/boards/share-block.svg) | ![Black to move, clock zero, raw en passant target f3](docs/boards/share-push.svg) |

Both are first occurrences with all castling rights. No black pawn
can capture on f3, so the different raw en passant fields give the
same repetition key. In the single-step case neither line has a target.

| Reversing colors, only 5...g6 answers the check | From the other exit, Black can play 5...f5 |
| --- | --- |
| ![After 1.e3 a6 2.e4 b5 3.Nc3 f5 4.Bxb5 Bb7 5.Qh5+, clock two](docs/boards/share-f5.svg) | ![After 1.e3 a6 2.e4 b5 3.Nc3 Bb7 4.Qh5 g6 5.Bxb5, clock zero](docs/boards/share-mirror.svg) |

Here the double push leaves f6 as an unusable target. The
[example theorem](SolveChess/Reflect/ShareExample.lean) proves
reachability and equality of the game values in **both move orders**
for each pawn advance. It compares the checked position **before**
the forced block with the other position **after** the pawn advance.
It does not determine the common value.

**What the checker requires.** For each attack the defender can
mate, play into a listed row at an adequate clock, or use a reply
required by an independent exit. The last option checks a legal
attack at that exit, equality of repetition keys after the attacks,
and a source clock at most the local clock after the moves. The
[proof](SolveChess/Reflect/Share.lean) stays below clock 99 on
both turns of the source line. This rules out relying on a claim
by intended move in place of a reply. A derived row cannot supply
this kind of evidence, which prevents a circular justification.

The [search](checks/share.cpp) removes requests one at a time.
If a move loses its last reply, the parent row can no longer be
used. Follow these losses back through the table and undo the
change if it costs a required row. The revised search tries 16
orders. We have no proof of optimality. The previous minimum
counts keys after explicit fourth replies with fixed earlier rows.
Here an independent proof can supply a reply before we name its
destination, so that minimum does not count independent proofs.

In the smaller revised plan, 48,603 attacks have direct replies
and 881 share replies at 644 distinct keys. Of those 881, the raw
en passant field differs in 435 and the source clock is earlier
in 376. The groups overlap. **361 independent exits** still fail
the material screen. The material-filtered plan has no such flags
and shares replies for 778 attacks. The revised plans have 18,725
independent keys in common, all with matching clocks.

The [compiled Lean checker](Share.lean) replays both original books
with `Develop.check`, including the timing test, and checks the paired
histories of the exits. None of the four reduced tables passes that
test with shared attacks switched off. Keep the original books for
finite deadlines. For the full game, the checker instead runs
`roots` and `Share.check`, plus `Share.preserves` for the fixed plans.
The [independent replay](checks/share.py) checks the replies and
both histories of each shared attack. Lean's kernel checks the
general theorems and the example above. The large table runs use
compiled code.

Given a valid full-game continuation bound for the remaining pairs,
`Share.finish` constructs both players. In the other direction,
`Share.decisive` says that a decisive opening would require at least
one retained pair where White wins on the direct line and Black wins
on the reversed line. Finite mate tests cannot supply that bound.

To reproduce, generate the two books and the circuit results below.

```sh
lake build share SolveChess.Reflect.ShareExample --wfail
lake env lean -j1 -M2048 -DwarningAsError=true checks/Share.lean
g++ -std=c++20 -O3 -Wall -Wextra -Werror checks/share.cpp -o .lake/share
for mode in queen queen-material; do
  base=".lake/$mode"
  .lake/share "$base-joint-book.tsv" "$base-circuits.tsv" "$base-fixed.plan" "$base-revised.plan"
  lake exe share "$base-joint-book.tsv" "$base-fixed.plan" "$base-fixed.tsv" \
    "$base-revised.plan" "$base-revised.tsv"
done
uv run checks/share.py .lake > .lake/shared-moves.tsv
```

#### Can repeated checks close an opening exit?

**Two pairs now have a defense for the rest of the game.** The
[books below](#when-should-two-attacks-stay-separate) keep every
move and clock. Each pair asks for a Black defense in the direct
opening and a White defense after splitting the pawn move.
Both books contain the same two newly protected pairs.

| Fixed book | After the earlier wins | After adding checking defenses | After one pass over the rest |
| --- | ---: | ---: | ---: |
| Exclude the queen attack | 19,794 | 19,792 | **19,792** |
| Also keep the material filter | 20,161 | 20,159 | **20,159** |

No exits were avoided or introduced. The last column tries each
remaining position at the clock in its row, with access to the
merged library and any rows accepted earlier in the pass. No
additional row passed. A larger batch could still contain positions
that support one another.

**The first pair.** In the direct opening White has three legal
answers to the queen check. Black mates after either `5.Bf4 Qxf4#`
or `5.Ke3 Qf4#`. What happens after the third answer, `5.Kg3`?

| Black defends after `1.d3 e5 2.Kd2 Bb4+ 3.Ke3 Qg5+ 4.Kf3 Qf5+` | White defends after `1.e3 d6 2.e4 Kd7 3.Bb5+ Ke6 4.Qg4+ Kf6 5.Qf4+` |
| --- | --- |
| ![White to move, first occurrence at clock 6.](docs/boards/circuit-f5.svg) | ![Black to move, first occurrence at clock 6.](docs/boards/circuit-f4.svg) |

| Direct line after `5.Kg3 Qg6+ 6.Kf3 Qf5+` |
| --- |
| ![White to move, second occurrence at clock 10.](docs/boards/circuit-repeat.svg) |

The board, turn, castling rights and en passant status match the
first diagram. The halfmove clock has risen from 6 to 10. The key
has occurred **twice**, so repetition alone gives no claim yet.
Black can answer all three moves again. The proof also covers every
way White could have left this loop after `5...Qg6+`.

**The second pair.** A pawn blocks the bishop and the bishop
retreats. The clock is now 3. Each diagram shows a first occurrence.
Here the direct answers are `5.Kf3`, `5.Ke4` and `5.f4`. The
defense covers all three and every subsequent escape.

| Black defends after `1.d3 e5 2.Kd2 Bb4+ 3.c3 Bf8 4.Ke3 Qg5+` | White defends after `1.e3 d6 2.e4 Kd7 3.Bb5+ c6 4.Bf1 Ke6 5.Qg4+` |
| --- | --- |
| ![White to move at clock 3.](docs/boards/circuit-g5.svg) | ![Black to move at clock 3.](docs/boards/circuit-g4.svg) |

**Why this works for the whole game.** At each fork the
[checker](SolveChess/Reflect/Circuit.lean) requires a legal checking
reply to every legal escape. Each branch ends at checkmate or at a
key already encountered earlier on that branch. The
[proof](SolveChess/Reflect/CircuitSound.lean) establishes the replies
at a fork before reusing them further down the path. Matching keys
allow the same moves and yield the same position after each move.
The resulting set is closed under attack followed by a chosen reply.
The [player](SolveChess/Reflect/CircuitResult.lean) can defend at
any clock and with any prior history. A separate legal path to mate
proves the opening was live. That path may require cooperation.

The [search](checks/circuit.cpp) considered 269 second attacks,
3,008 third attacks, 29,707 fourth attacks and 305,238 fifth attacks.
It skipped attacks already admitting a checking mate within six
plies and looked for a check followed by at most five more rounds
before each branch closes. The [54 checked plans](SolveChess/Reflect/CircuitData.lean)
give 52 distinct keys before the first check and 54 after it.
They add 401 keys to the defense, including 269 with legal moves.
Only two of those keys are exits in either book. The 50 plans
starting after a fifth reply each handle one possible attack.
To close an earlier exit, the defense must handle *all* attacks
there.

Among the 19,792 remaining pairs, 36 allow at least one fifth
attack with a certified first check from the new plans. Those 36
positions offer 737 legal attacks. The entry keys of the new plans
answer 53 of them, representing 47 distinct keys after transpositions.
The material book has 35 such positions, with 52 attacks covered
out of 713. This narrower count only tests entry into the 54 plans.

The new proofs establish a draw or better for the defender.
Whether either side can force a win from the opening remains unknown.

To reproduce, first generate the two books in the next section.
The [independent replay](checks/challenge.py) plays both colors
against every escape until mate or the first return. The compiled
player can switch between plans at a shared key. It reaches 518 mates
and 255 returns across the two colors. For each of the 108 histories
the replay also follows one loop until an automatic fivefold draw.
The players can decline earlier optional claims. The test compares the
closed and remaining rows with the original exits, including clocks.

```sh
lake build combine --wfail
g++ -std=c++20 -O3 -Wall -Wextra -Werror checks/circuit.cpp -o .lake/circuit
.lake/circuit .lake/queen-joint-book.tsv > .lake/circuits.txt
uv run checks/circuit.py .lake/circuits.txt .lake/CircuitData.lean
diff -u SolveChess/Reflect/CircuitData.lean .lake/CircuitData.lean
lake env lean -j1 -M2048 -DwarningAsError=true checks/Circuit.lean
for mode in queen queen-material; do
  lake exe combine --circuits ".lake/$mode-joint-book.tsv" \
    ".lake/$mode-circuits.tsv" ".lake/$mode-remaining.tsv"
done
uv run checks/challenge.py .lake/build/bin/combine .lake > .lake/circuit-games.tsv
lake exe combine --circuits --play d2d3 e7e5 e1d2 f8b4 d2e3 d8g5 e3f3 g5f5 -- f3g3 '?'
```

#### When should two attacks stay separate?

**The smaller book has 19,794 paired exits.** Fix the first two replies
of the compact book and change the third and fourth together.
The [search](checks/joint.cpp) tried 72,297 replies at 2,942
decisions. For each change it regrouped the affected fourth attacks,
estimating how many different destinations they would need.
It used a greedy estimate and short fingerprints only for choosing
third replies. The [final search](checks/cover.cpp) uses full keys.
The [Lean checker](Covers.lean) replays the moves and verifies both
bounds independently.

This book allows 29,707 distinct fourth attacks, up from 25,776.
The extra attacks pay off because more of them can share a response.
The new internal table has 2,698 opening rows and 1,388 positions
with checked defenses at every clock. Of the attacks, 28,996 still
need a continuation outside those tables.

| Restriction on new replies | Minimum keys with the new internal rows fixed |
| --- | ---: |
| Exclude immediate mate | 19,793 |
| Also exclude the three-ply queen attack below | **19,794** |
| Keep the material filter and exclude immediate mate | 20,160 |
| Keep the material filter and exclude both threats | **20,161** |

**Why the extra key is necessary.** These two move orders begin
`1.e3 e5 2.Bd3 Bb4`. Both leave Black to move with all castling
rights, clock five, no en passant target and no previous occurrence.

| A after `3.Qf3 Nc6 4.Bg6` | B after `3.Bg6 Qh4 4.Qf3` |
| --- | --- |
| ![A with the separate reply hxg6.](docs/boards/overlap-a.svg) | ![B with the separate reply Nf6.](docs/boards/overlap-b.svg) |

A has 33 legal replies, B has 44. Only two destinations are common.
Both give White the move at clock six. All castling rights remain.
Neither has an en passant target or a previous occurrence.

| A plays `Nb8` and B plays `Qd8` | A plays `Qh4` and B plays `Nc6` |
| --- | --- |
| ![White mates on f7 immediately.](docs/boards/overlap-short.svg) | ![White captures f7 and forces the king to d8.](docs/boards/overlap-long.svg) |
| `5.Qxf7#` | `5.Qxf7+ Kd8 6.Qe8#` |

The second destination passes the immediate mate and material checks.
The one extra escape on d8 buys Black just one move.
In both corrected books A plays `4...hxg6`, resetting the clock,
and B plays `4...Nf6`, leaving it at six.

| The second destination with colors reversed |
| --- |
| ![Black to move after the split opening, clock six.](docs/boards/overlap-mirror.svg) |

Here `1.e3 e6 2.e4 Bd6 3.Bb5 Qf6 4.Nc3 Bg3 5.Qh5` leaves Black to
move with all castling rights, no en passant target and no earlier
occurrence. Black wins by `5...Qxf2+ 6.Kd1 Qe1#`.
[Lean checks the wins](SolveChess/Reflect/Overlap.lean) for both
destinations, both ways of reaching them and both colors. The kernel
also verifies that the two attacks cannot use a single defensible key.

**Why this changes the lower bound.** For any list of attacking
moves and any deadline in plies, [Cover.required](SolveChess/Reflect/Cover.lean)
lets us reject replies that lead to a verified forced mate. It checks
the clock margin including the two plies entering the destination.
A full-game upper bound would contradict that win. For this example
we give White just `Qxf7` and `Qe8` and three plies. Black may
play every legal defense. The search excluded all mates in two.
The compiled Lean checker needs only immediate mates and those two
queen moves to prove the matching lower bound. This rules out **every**
19,793-key full-game continuation table with these fixed internal
rows. Whether the 19,794-key table is defensible remains open.

**What was proved and what was avoided.** Of 121 checking
counterattacks, 20 reached positions already covered by our library.
The [101 new plans](SolveChess/Reflect/JointData.lean) add
141 protected keys, including 43 live positions. The
[combined players](SolveChess/Reflect/Joint.lean) can start with
the move entering any of 479 plans. Those histories give 477 distinct
keys before that move and 478 after it. The independent replay plays
out 1,606 lines to mate across both colors. At an arbitrary history
the closed region guarantees a draw or better. The forced wins use
the checked histories and deadlines.

Holding the previous book fixed, the expanded library leaves all
20,704 outstanding pairs open. Changing replies avoids 7,962 and
introduces 7,052. Of 12,742 shared keys, seven now need a lower
clock, 110 allow a higher clock and 12,625 keep the old clock.
The [independent comparison](checks/overlap.py) checks the same
accounting for the material book. The smaller candidate fails the
material filter at 361 keys. Both corrected books survived the
search for mate in four and the seven-turn test with at most one
non-check. Those finite tests do not establish full-game safety.

To reproduce, start with the books above and `.lake/played-library.tsv`.

```sh
lake build combine covers --wfail
lake env lean -j1 -M2048 -DwarningAsError=true checks/Joint.lean
g++ -std=c++20 -O3 checks/joint.cpp -o .lake/joint
.lake/joint .lake/material-book.tsv .lake/joint-attacks.txt > .lake/joint-home.tsv
uv run checks/joint.py .lake/joint-home.tsv .lake/joint-attacks.txt .lake/played-library.tsv \
  .lake/tactical-book.tsv .lake/all-wins.tsv .lake/JointData.lean > .lake/joint.tsv
diff -u SolveChess/Reflect/JointData.lean .lake/JointData.lean
uv run checks/lines.py .lake/build/bin/combine --library --joint > .lake/joint-games.tsv
for mode in tactical material queen queen-material; do
  .lake/cover "$mode" .lake/joint.tsv - ".lake/$mode-joint-proof.txt" > ".lake/$mode-joint-book.tsv"
  lake exe covers "$mode" .lake/joint.tsv - ".lake/$mode-joint-book.tsv" ".lake/$mode-joint-proof.txt"
done
uv run checks/overlap.py .lake
lake exe combine --joint .lake/queen-joint-book.tsv .lake/joint-wins.tsv .lake/joint-left.tsv
```

#### How few continuations can the fourth replies leave?

**20,704 new position keys are necessary for this particular table
method.** Keep all 3,642 internal rows of the compact book, including
their clocks, and the 26 proved exits. For each attack the defender
may return to an internal row, use a proved exit or choose any legal
reply into a new table. A single proof can cover many keys. The
minimum counts the keys that proof would have to cover.

The [search](checks/cover.cpp) and the [independent Lean checker](Covers.lean)
agree on three exact minima for this choice of earlier rows.

| Allowed new replies | Minimum distinct new keys | What the example table does |
| --- | ---: | --- |
| Any legal move | 20,700 | Four exits allow immediate mate against the defense |
| Exclude immediate mate | **20,704** | Avoids 4,681 old keys and introduces 1,992 |
| Also keep the material filter | **21,145** | Avoids 3,833 old keys and introduces 1,585 |

This is a reduction from 23,393 open pairs by **changing fourth
replies**. The same 26 pairs have full-game proofs. No additional
full-game wins are counted. Of the keys shared with the compact book,
197 require a lower clock in each new candidate. No shared key
requires a higher clock. We check both move orders at the new clocks.

**Why four more keys matter.** The [necessity theorem](SolveChess/Reflect/Cover.lean)
applies to any new table for which a valid full-game bound covers
every entry. The stored clocks are all below 148, so two more plies
still leave the clock below 150. At that clock a bound against White
cannot allow White to mate immediately. Every successful table must
therefore also pass the second test, even if the search did not ask
for it. This does not prove that the 20,704 keys are defensible.

**What the two candidates trade.** The material test allows Black
to be down one pawn, including after an immediate capture and
recapture. The smaller candidate introduces 436 keys relative to
the material candidate. [Independent comparison](checks/covers.py)
found that 435 of those fail the material test. Both candidates
survived the search for mate within four further attacks and the
test for seven attacking turns with at most one non-check. The
material rule is a search preference. Neither finite test proves
a defense for the rest of the game.

**Why counting attacks overestimates the work.** These are three
attacks in the fixed table. Black moves next in each.

| A | B | C |
| --- | --- | --- |
| ![Black to move at clock one. Nf6 is marked.](docs/boards/cover-first.svg) | ![Black to move at clock zero. Bxb4 is marked.](docs/boards/cover-second.svg) | ![Black to move at clock zero. Nf6 is marked.](docs/boards/cover-third.svg) |

All castling rights remain. B has a raw en passant target on b3,
but Black has no legal en passant capture. A and C have no target.
Each position has occurred once. The [kernel example](SolveChess/Reflect/CoverExample.lean)
checks that **any two** can share a destination, and that **no one
key** covers all three.

| Attacks | Black's reply in the first | Black's reply in the second |
| --- | --- | --- |
| A and B | `Nf6` | `Bxb4` |
| A and C | `Nb8` | `Bxb4` |
| B and C | `Nb8` | `Nf6` |

The 20,704-key candidate uses the first and last rows of this comparison.
For A and B the shared destination needs a defense from clock zero.

| From A, clock two | From B, clock zero |
| --- | --- |
| ![White to move after Nf6, clock two.](docs/boards/cover-first-return.svg) | ![White to move after Bxb4, clock zero.](docs/boards/cover-second-capture.svg) |

Both positions retain all castling rights, have no en passant target
and have occurred once. Capturing the pawn resets the clock. Moving
the knight leaves it running. A continuation that works only from
clock two would leave B uncovered.

**How the minimum is checked.** The search found 25,776 distinct
fourth attacks, of which 25,253 need new keys. It connects attacks
that have an allowed destination in common. The largest connected
component has 16 attacks. For each component the search chooses an
uncovered attack, tries each possible destination and solves the
remaining subset. Recording the best answer for each subset makes
the calculation finite and small.

For the lower bound the checker regenerates every legal reply to
selected attacks. It rejects a request to count an attack that
can return to either fixed table. It keeps any key the search
tried to omit without a valid reason. Different groups must have
disjoint destination sets. Within a group the checker rules out
every smaller cover by trying each key in the first remaining row.

For the 20,704 result, 20,675 single attacks each require one key.
The other twelve groups require 29 more keys between them.
[Lean proves that these costs add](SolveChess/ReplyCover.lean).
The large numerical checks run in compiled Lean. The kernel checks
the general theorems and the three-attack example.

This lower bound applies only to tables with these fixed earlier
rows and proved exits. We can change earlier moves, enlarge the
proved region or use a proof that covers a family of keys without
listing each one.

Starting with the compact book and the 26 prior wins above, run

```sh
lake build covers SolveChess.Reflect.CoverExample --wfail
lake env lean -j1 -M2048 -DwarningAsError=true checks/Cover.lean
g++ -std=c++20 -O3 checks/cover.cpp -o .lake/cover
for mode in legal tactical material; do
  .lake/cover "$mode" .lake/compact.tsv .lake/all-wins.tsv ".lake/$mode-proof.txt" > ".lake/$mode-book.tsv"
  lake exe covers "$mode" .lake/compact.tsv .lake/all-wins.tsv ".lake/$mode-book.tsv" ".lake/$mode-proof.txt"
done
uv run checks/covers.py .lake/compact.tsv .lake/material-book.tsv .lake/tactical-book.tsv .lake/legal-book.tsv
```

#### How often must a winning player stop giving check?

**On some line, at least three of the winner's first four turns
must be moves without check.** This applies to either color and
to a forced win of any length. The kernel has checked this result
from the opening without assuming anything about the large table.

The [short defense](SolveChess/Reflect/Early.lean) starts with the
e-file plan. Neither of the first two attacks can check. If the
third gives check, one of ten candidate replies prevents every
legal check on the fourth turn. The [proof](SolveChess/Reflect/EarlyResult.lean)
follows the winning strategy until it has played three non-checks.
Even at that point the same strategy must still win.

We can also ask what a winning strategy must do later in the game.

The [exit theorem](SolveChess/Reflect/ReachExit.lean) follows the
winning strategy on a legal line until it reaches a listed exit.
Every reply preserves the attacker's obligation to win. A return to
an earlier row still decreases the game's termination measure, so
the defense cannot stay in the table forever against a winning player.

The [test for a sustained attack](SolveChess/Reflect/Pressure.lean) gives the attacker
credit for mate **or** for reaching the end of the search within an
allowance of non-checking moves. A capture without check spends one.
If the test fails at every exit, Lean proves that the defender can
force the attacker to exceed the allowance on some legal continuation.
The game is then still live, and the same strategy must still win.

The compiled search found **zero** successes across the 27,824 direct
exits in both tests. Subject to the table and search results, a
winning strategy must allow each of the following continuations.

| Attacker's turns after the exit | Moves without check the defender can force |
| --- | --- |
| Within seven | At least two |
| Within ten | At least three |

These lines can differ. Each test starts at the exit, which can occur
later than the fourth round. The longer test runs on manual CI builds.

**Seven is sharp for this test on this table.** Only one exit
permits six attacking turns with at most one non-check. White
starts with `5.Qxf7+`. The defender can interrupt the attack on
turn seven. A separate search found no forced mate in six here.

![White to move after 1.Nh3 e5 2.Ng5 Nc6 3.c3 Nf6 4.Qb3 Ke7. The queen can take f7 with check.](docs/boards/develop-pursuit.svg)

The clock reads three, only White can castle, and there is no en
passant target. No position has repeated. The [independent replay](checks/rush.py)
checks both durations at this exit. This is a limit on how often
White can keep checking, with no guarantee of a material advantage.

```sh
.lake/rush 7 .lake/develop.tsv --sustain 1
.lake/rush 10 .lake/develop.tsv --sustain 2
# Exit status 1 means at least one attack succeeded.
status=0
.lake/rush 6 .lake/develop.tsv --sustain 1 > .lake/six.tsv || status=$?
test "$status" -eq 1
uv run checks/rush.py --pursuit .lake/six.tsv
.lake/rush 6 .lake/six.tsv
```

#### How soon can a player force a single check?

**The opening search gives different answers for the two colors.**
It counts a check immediately, even if the checking piece is lost
or the opponent can mate in reply. The defender may check first.
The search uses legal moves and ignores draw rules.

| Deadline for the attacker's first check | White can force it | Black can force it |
| --- | --- | --- |
| Fourth turn | No | No |
| Fifth turn | Yes | No |
| Sixth turn | Yes | No |
| Seventh turn | Yes | No |

For White, one move must work against every reply. For Black,
the attack must work against **every** first move by White.
The earliest forced check by Black is still open. The calculation
gives no reason to expect the move that checks soonest to win.

For White's deadline, the [search](checks/rush.cpp) exports two
strategies. A [separate replay](checks/first_check.py) supplies all
opposing moves with python-chess. It verified 10,956 Black choices
against 228,215 attacks through turn four. Then it verified 5,591
White choices, with all 5,341 branches ending in check by turn five.
The move stream gives one choice at a time, visiting the opponent's
replies in UCI order. Missing, illegal and extra moves fail the replay.

The [Lean theorem](SolveChess/Reflect/FirstCheck.lean) concerns
the negative answers. If a winning strategy exists, a negative
test forces that same strategy to play through the entire window
on some live line without giving a single check. This would include
Black's first seven turns. The table above comes from the compiled
search. Kernel replay of those numbers remains open.

```sh
for n in 4 5 6 7; do .lake/rush --first-check "$n"; done
.lake/rush --plans > .lake/plans.txt
uv run checks/first_check.py .lake/plans.txt
# Repeat with the checking-move filter disabled.
for n in 4 5 6 7; do .lake/rush --full-check "$n"; done
```

#### Why change the earlier policy?

The [earlier proof](SolveChess/Horizon/Result.lean) covered three
attacks by moving the knight out and back repeatedly. Against White,
Black played `Nf6` then `Ng8`. Against Black, White played `Nf3`,
`Ng1`, `Nf3`. **Both policies fail if continued unchanged.** Lean
checks these legal lines and proves that each policy permits its
own defeat. The clock is five on both boards. Each position has
occurred once.

| Black repeated `Nf6`. White mates with `Qxf7#` | White repeated `Ng1`. Black mates with `Qxf2#` |
| --- | --- |
| ![White queen h5 can capture f7 with the bishop on c4 supporting it.](docs/boards/knight-black.svg) | ![Black queen h4 can capture f2 with the bishop on c5 supporting it.](docs/boards/knight-white.svg) |

One move earlier, `d6` for Black or `d3` for White gives the king an
escape. [Lean checks](checks/Horizon.lean) all immediate attacks after
each replacement. Other positions require different replies.

#### Earlier three-attack measurements

[The exporter](Cuts.lean) lists every path against the policy up to
the defender's next turn. Paths that reach the same repetition key
share the request with the smallest halfmove clock. The [cut
checker](SolveChess/Horizon/Cuts.lean) verifies that the index returns
the right key with a clock no greater than the actual one on every
path. A full defense at that clock would cover all those paths.

| Compiled measurement | Black defending | White defending |
| --- | ---: | ---: |
| Plies before changing policy | 5 | 6 |
| Paths | 11,048 | 11,043 |
| Distinct keys | 3,036 | 3,033 |
| Covered by the two-pawn and material bounds | 0 | 0 |
| Keys where the knight move is illegal | 14 | 23 |
| Keys where it allows immediate mate | 2 | 4 |
| Keys with a reply surviving the next attack | 3,036 | 3,033 |
| Final attacking moves checked over all paths | 301,906 | 302,259 |

The [extension test](SolveChess/Horizon/Extend.lean) found replies
surviving the fourth attacking turn. An [independent replay](checks/cuts.py)
using python-chess verified the exported paths, minimum clocks and
all 604,165 final attacking moves. These figures use the earlier knight
policy. The fourth-turn kernel proof above uses a different defense.

The [joining theorem](SolveChess/Horizon/Join.lean) gives a way to
finish. For each side we need checked bounds covering every live
endpoint. The strategy changes at the chosen ply, even when the
halfmove clock has reset. [The five-piece test](checks/Duel.lean)
uses this theorem to enter the verified two-pawn defense after a
capture. Both opening frontiers remain open. If a position is a
forced loss, the defense has to change earlier.

```sh
lake build cuts --wfail
lake env lean -j1 -M2048 -DwarningAsError=true checks/Horizon.lean
lake exe cuts --rows > .lake/cuts.tsv
uv run checks/cuts.py
```

### Can the defense last until a capture?

**Yes, for either color.** [Lean proves](SolveChess/Contact/Necessary.lean)
that every forced win from move one must still be a forced win in a
live game with fewer than 32 pieces. This holds against every choice of
preferences in the defense below. A pawn move can reset the clock
without ending the defense. Even the capture that first takes play
outside the defense cannot deliver mate.

The [guard](SolveChess/Contact/Patrol.lean) adds two squares for the
other knight to the [king shelter](SolveChess/Shelter/Pattern.lean).
The attacker moves next and there is no en passant target. The
pattern restricts 16 squares. The other 48 can hold any pieces
except an extra defending king. Against every legal attack the king
survives the move. After each noncapture the defender can either
make a capture or restore the pattern. The proof applies again
after restoration, with no fixed move limit.

The [policy](SolveChess/Contact/Keys.lean) also accepts a different
quiet move if it survives every immediate attack and leaves a reply
after every noncapture. It can keep playing after a capture when this
test still passes. When possible, the defender claims a draw now or
by declaring the selected move.

#### Which positions need a continuation?

An [exit](SolveChess/Contact/Exit.lean) is the first ongoing state
outside the policy's safety test. Every exit follows a capture.
With the defender to play, no legal capture or restoration is
available. With the attacker to play, at least one move either mates
or leaves the defender without a capture or restoration after a
noncapture.

[Each capture removes exactly one piece](SolveChess/Contact/Count.lean),
including en passant and promotion captures. As a result, no earlier
key can ever recur. We can [discard the entire preceding history](SolveChess/Contact/Fresh.lean)
and start each exit with clock zero and one copy of its key. The proof
preserves future claims by intended move as well as immediate claims.
It also translates strategies that read the full history.

For fixed preferences, [`exact_criterion`](SolveChess/Contact/Criterion.lean)
gives a necessary and sufficient condition for a non-losing continuation.
Check each exit with the empty repetition set and clock zero. The
attacker must have no forced win at any of them. One losing exit rules out those
preferences. Two successful covers, one per color, would give a
playable draw via [`finish`](SolveChess/Contact/Join.lean) using checked
bounds. **Neither cover has been established.**

#### Why allow quiet moves outside the guard?

Suppose the defender insists on a capture or the complete guard while
all 32 pieces remain, then plays freely. [Both colors lose under this
restriction](SolveChess/Contact/Choice.lean). The attacker advances the
b-pawn twice, limiting the defender's pawn to one advance, then brings
a bishop, knight and queen to bear on the same pawn beside the king.

| Black defending, White plays `Qxf7+` | White defending, Black plays `Qxf2+` |
| --- | --- |
| ![White queen and bishop attack f7, also guarded by the white knight on g5.](docs/boards/guard-black.svg) | ![Black queen and bishop attack f2, also guarded by the black knight on g4.](docs/boards/guard-white.svg) |

Both examples have clock nine and one occurrence. The guarding knight
has to take the queen. The bishop then mates on the attacker's ninth
move. [Lean replays the attacks](SolveChess/Contact/Overload.lean)
against all seven Black lines and eight White lines, including all
legal replies after the queen sacrifice. An [independent replay](checks/contact.py)
counts the lines with python-chess. [The proof](SolveChess/Contact/Refute.lean)
also rules out an earlier automatic draw or a claim with any intended
move, including a move outside the restriction.

#### What happens if the other knight develops toward the center?

[These replies](SolveChess/Contact/Counter.lean) interrupt the attacks
above. The defender takes the c-pawn with check. The attacker's next
planned move would leave the king in check.

| Black can play `Nxc2+` at clock two | White can play `Nxc7+` at clock zero |
| --- | --- |
| ![Black knight on b4 can take c2 with check.](docs/boards/counter-black.svg) | ![White knight on b5 can take c7 with check.](docs/boards/counter-white.svg) |

The attacker can take that knight with the queen. The first capture
stays inside the defense. The second leaves it. Each position below
has 30 pieces, clock zero and one occurrence. The defending side
has given up a knight for a pawn.

| Black to move after `Qxc2` | White to move after `Qxc7` |
| --- | --- |
| ![Black to move after White captured the knight on c2.](docs/boards/exit-black.svg) | ![White to move after Black captured the knight on c7.](docs/boards/exit-white.svg) |

The search through seven plies found no certificate for either
continuation. Both positions remain open. Other attacks settle the
question of whether to keep these particular move preferences.

#### Can we fix the defense by replacing losing captures?

**Both versions of the countercheck policy lose.** The first exit
can already allow mate in one, regardless of the strategy that takes
over. [Lean checks the moves from the opening](SolveChess/Contact/Failure.lean),
including every earlier decision of the defender. Each board in this
section is a first occurrence, with no en passant target.

| White chose `6.Nxf7`. Black mates at clock zero. | Black chose `8...Nxc1`. White mates at clock zero. |
| --- | --- |
| ![Black can mate with Bxf2. White retains both castling rights.](docs/boards/attack-white.svg) | ![White can mate with exf7. Black retains both castling rights.](docs/boards/attack-black.svg) |

[Go back one move](SolveChess/Contact/Deflect.lean). Each defender
has three legal captures. Exactly one avoids immediate mate in
each case. This test leaves the value after the replacement open.

| White can play `6.Nxh7+` at clock one. | Black can play `8...dxe6` at clock zero. |
| --- | --- |
| ![White knight on g5 can take h7 with check.](docs/boards/parry-white.svg) | ![Black pawn on d7 can take the white pawn on e6.](docs/boards/parry-black.svg) |

The [repair rule](SolveChess/Contact/Repair.lean) changes a capture
only when the resulting position leaves the policy and the attacker
has a proved win. It tries another capture that passes the test,
then the first legal move that stays inside. It keeps the original
move if both searches fail. [The test](SolveChess/Contact/Tactics.lean)
can use immediate mates, previously checked wins, or both.
[Lean proves](SolveChess/Contact/Preserve.lean) that the change
preserves every successful defense. It also preserves **every line
that stays inside**, which limits what it can fix.

[Two different attacks](SolveChess/Contact/Limit.lean) defeat **any
finite sequence** of these repairs to the countercheck policy, even
if we choose a new test each time and play freely after the first exit.

| White to play on move eight, clock one | Black to play on move ten, clock one |
| --- | --- |
| ![White can move the f-pawn to f3 to avoid immediate mate.](docs/boards/corner-white.svg) | ![Black can move the knight from a1 to b3 instead of taking d2.](docs/boards/detour-black.svg) |

* **White** has 25 legal moves. Black can play `Qxf2#` against 23.
  Only `f3` and `f4` avoid immediate mate. Both allow `...Qh4+`,
  after which White has no capture or restoration. The policy rejects
  both quiet moves. We have to change an earlier decision or expand
  the rule for quiet moves. White's unrestricted result here is open.
* **Black** has one capture, `10...Rxd2`, which allows `11.Qxf7#`.
  The [first move that stays inside](SolveChess/Contact/Fallback.lean)
  is `10...Nb3`. Every repair here must keep the capture or choose
  this same knight move. The knight move also loses.

| After `10...Nb3`, White to play at clock two | After `11.Kxf2`, Black to play at clock zero |
| --- | --- |
| ![White can take the black rook on f2 with the king.](docs/boards/remove-rook.svg) | ![Black can play Nxc1, one of 16 legal moves.](docs/boards/corner-black.svg) |

**The 24-piece game on the left is a proved White win.**
The [playable solution](SolveChess/Contact/Limit.lean) takes the
rook and plays `12.Qxf7#` after **all 16 legal replies**.
[The capture](SolveChess/Contact/MateTwo.lean) rules out a draw claim
now or with any intended reply. No earlier position can recur because
it had more pieces. Black can choose other moves before this game
starts. The result from move one remains open.

For the next defense search, reject a whole prefix when every allowed
move loses. Also test moves that keep play inside. A winning attack
can begin before the first exit, as the king capture shows.

```sh
lake build SolveChess.Contact.Choice --wfail
lake build SolveChess.Contact.Counter --wfail
lake env lean -j1 -M2048 -DwarningAsError=true checks/Contact.lean
lake build SolveChess.Contact.Deflect --wfail
lake build SolveChess.Contact.Limit --wfail
lake env lean -j1 -M2048 -DwarningAsError=true checks/Tactics.lean
uv run checks/contact.py
lake exe opening 7 1000000 b2b4 g8h6 b4b5 b8c6 e2e4 c6b4 f1c4 b4c2 d1c2
lake exe opening 7 1000000 g1h3 b7b5 b1c3 b5b4 c3b5 e7e5 b5c7 d8c7
```

### Must a winning player give up a piece?

**Yes, on at least one line against this defense.** Count each king
and pawn as one piece. If White or Black has a winning strategy,
[Lean proves](SolveChess/Entry/Necessary.lean) that following it must
allow a game with all these properties.

* The defender has a first chance to capture. No draw can be claimed
  now or by declaring any legal move.
* **Every legal capture** leaves the attacker to move with 15 pieces.
  The defender has 15 or 16. There are exactly 30 or 31 pieces left.
* After each capture the game is ongoing and the same attacking
  strategy must still win. Each continuation is also a win when
  started with a fresh history and clock zero.

This is a necessary condition on a forced win from move one. It
does not imply that a winning strategy exists or that every game
must include a capture.

#### How soon can the defender take a piece?

**By its third move, for either color.** [Lean proves the deadline
is sharp](SolveChess/Tempo/Result.lean) in the legal move tree. The
other side can prevent a capture through move two, even if the player
seeking a capture chooses moves based on the whole line. Every turn in
the positive proof has a legal move.

[The short plan](SolveChess/Tempo/Test.lean) starts by advancing the
king's pawn one square. Take a piece at the first opportunity.
Otherwise bring the queen out in front of the bishop's pawn on the
kingside. Black needs one exception to that queen move.

| White can play `3.Qxf7+` | Black can play `3...Qxf2+` |
| --- | --- |
| ![After e3 Nf6 Qf3 Ng8. White to move.](docs/boards/tempo-white.svg) | ![After c3 e6 Nf3 Qf6 Ng1. Black to move.](docs/boards/tempo-black.svg) |

Both clocks read three. Each board here and below is a first
occurrence with all castling rights and no en passant target.
In both examples the king can take the queen. The proof concerns
the availability of a capture. It assigns no value to the exchange.

| The knight threatens a fork. Black can play `2...Bc5` | After `3.Nxc7+` Black can play `3...Qxc7` |
| --- | --- |
| ![After Nc3 e6 Nb5. Black to move, clock one.](docs/boards/tempo-knight.svg) | ![After Nc3 e6 Nb5 Bc5 Nxc7+. Black to move, clock zero.](docs/boards/tempo-recapture.svg) |

The knight can arrive via a3 or c3. Moving the bishop keeps the
queen on d8 to answer the check. These are the two exceptions among
the 293 lines where Black needs a second move before taking anything.

**What does that prove about a win in the full game?** For every
winning strategy, [one legal line following it](SolveChess/Tempo/Frontier.lean)
must reach a listed position before the defender's third move or
on that turn. Every legal capture there must leave a live win
for the very same strategy, even if it uses history. The resulting
position also has to be winning with clock zero and fresh history.

| Defender | Lines before the capture | Distinct positions | Distinct positions after trying every capture |
| --- | ---: | ---: | ---: |
| White | 368 | 256 | 589 |
| Black | 7,648 | 2,782 | 6,582 |

[Lean counts the lines](SolveChess/Tempo/Count.lean).
[Independent replay](checks/tempo.py) also counts positions after
merging move orders. A forced Black win must survive a line with
15 Black pieces against all 16 White pieces. A forced White win
must survive 15 against 15 or 16. White can take first on 43 of
the 7,648 lines in the second row.

To rule out an attacking win this way, prove one safe capture per
listed position. [The strategy](SolveChess/Tempo/Play.lean) can play
from a checked table of those continuations. The table still has to
justify every later reply. Choosing the quickest capture could make
that impossible.

#### Can a player force a clean capture that quickly?

[No. The opponent can keep all 32 pieces on the board](SolveChess/Tempo/Exchange.lean)
until the player's third turn, when every legal capture takes a pawn
with a knight, bishop or queen that can be captured immediately on
that square. There may be no capture at all. The examples above
with the queens show why the distinction matters.

This applies to **all opening choices**. Against White the opponent
can send a knight out and back. Against Black the opponent starts
with the c-pawn and normally makes the same knight round trip.
Four of 445 move pairs need a different reply in the checked plan.
[A winning strategy](SolveChess/Tempo/Choice.lean) that chooses a
capture on this line must still win after the recapture. Delaying
the capture is another option.

```sh
lake build SolveChess.Tempo.Exchange --wfail
lake env lean -DwarningAsError=true checks/Tempo.lean
uv run checks/tempo.py
```

#### How can the defender force a capture opportunity?

Develop the king's knight to the edge and the queen's knight
toward the center. Keep all eight pawns at home. Move the queen's
rook one square and back while waiting. [The opening check](SolveChess/Entry/Opening.lean)
handles every move before both knights are in place, including an
early intrusion. Then [two patterns](SolveChess/Entry/Geometry.lean)
cover the defending side's three home ranks. The other 40 squares
can vary. The defending king must be unique.

| Black to play on move three, clock four | White to play on move three, clock two |
| --- | --- |
| ![Black has knights on c6 and h6. The arrow shows the alternative d5.](docs/boards/entry-white.svg) | ![White has knights on c3 and h3. The arrow shows the alternative d4.](docs/boards/entry-black.svg) |

On the left, the knight on c6 protects a7 when the rook leaves a8.
It also blocks the diagonal to the king if the d7-pawn takes an
intruder on e6. White has the corresponding protection on the right.
Both boards are first occurrences with all castling rights and no
en passant target.

[The entry proof](SolveChess/Entry/Challenge.lean) covers every legal
move. The pawn line stops sliders, and no knight can jump from outside
the three ranks to the back rank. On any of the 16 squares in front
of the back rank the defender has a legal capture, even after testing
for pins. If the attack stays outside, the [rook move](SolveChess/Entry/Wait.lean)
preserves the formation. A capture elsewhere may already be available.
A forced win must eventually allow one because a game cannot go on
forever and the attacker cannot mate before giving the defender that
chance.

[Lean counts the armies separately](SolveChess/Entry/Army.lean),
including castling, promotions and en passant. Until the defender
can capture, it still has 16 pieces on each attacking turn. The
attacker may take one on the last move. The defender's capture then
removes exactly one attacker. [All earlier keys](SolveChess/Entry/History.lean)
have too many pieces to recur.

#### Which moves should change before the first capture?

**Waiting with the rook loses for both colors.** In each example the
attacker offers the queen with check. This is the first chance for
the defender to take anything. The knight recapture is the only legal
move. [The resulting games](SolveChess/Entry/Rook.lean) below have
30 pieces, clock zero, one occurrence and no en passant target. The
defender has lost queenside castling rights.

| White mates with `7.Bxf7#` | Black mates with `7...Bxf2#` |
| --- | --- |
| ![White's knight on g5 protects the bishop's destination on f7.](docs/boards/entry-mate-white.svg) | ![Black's knight on g4 protects the bishop's destination on f2.](docs/boards/entry-mate-black.svg) |

An [alternative move](SolveChess/Entry/Pressure.lean) is allowed
before the first capture if it is legal and **every legal reply**
leaves a capture available. A reply that mates the defender fails
this test. The theorem about losing a piece holds for every move
suggestion passed through this check.

The arrows on the first pair of boards show two such moves. On
these specific lines, [Lean verifies](SolveChess/Entry/Center.lean)
that the defender can also avoid immediate mate after capturing.

| Change on move three | Legal replies | Capture choices covering all replies |
| --- | ---: | --- |
| Black plays `...d5` | 34 | `d5e4`, `c8h3` |
| White plays `d4` | 33 | `d4e5`, `d1d4`, `c3e4` |

Each reply permits at least one listed capture that passes the
immediate-mate test. [An independent replay](checks/contact.py)
checks all 67 replies. The values of the resulting games remain open.

**The central pawn suggestion also fails as a general defense.**
[A second attack](SolveChess/Entry/Slow.lean) moves the e-pawn just
one square and develops the knight toward the center. At every
earlier turn the suggested pawn move would allow a reply leaving
no capture. The policy keeps moving the rook. Once again the only
legal move at the first opportunity is the knight recapture.

| White mates with the e-pawn still on e3 | Black mates with the e-pawn still on e6 |
| --- | --- |
| ![White to play Bxf7 mate. The black rook has moved to b8.](docs/boards/entry-slow-white.svg) | ![Black to play Bxf2 mate. The white rook has returned to a1.](docs/boards/entry-slow-black.svg) |

The clock, occurrence count, castling rights and en passant target
match the earlier mating examples. Moving the e-pawn one square
leaves the d-pawn with one fewer target when it advances.

#### Can any immediate capture threat rescue the plan?

**No.** Even a strategy that reads the full history, takes any
available draw and plays freely from the first chance to capture
[has to break the rule](SolveChess/Entry/Result.lean). The defender
must do so on at least one legal line that actually follows its
strategy, by its seventh move. All 32 pieces are still on the board.

The attacker advances the c-pawn and e-pawn one square each before
developing the knight. The c-pawn can take a knight that tries to
fork the two pawns on the queenside. The e-pawn opens the queen's
diagonal while staying out of reach of the central pawn push.

| White mates on move eight | Black mates on move eight |
| --- | --- |
| ![White to play Bxf7 mate with pawns on c3 and e3.](docs/boards/entry-delay-white.svg) | ![Black to play Bxf2 mate with pawns on c6 and e6.](docs/boards/entry-delay-black.svg) |

The clock is zero. Each position has occurred once. The defender
retains only kingside castling rights and the attacker retains both.
There is no en passant target. In both cases the queen sacrifice
gave the defender its first chance to capture, with only one legal
reply.

[Lean checks the earlier choices](SolveChess/Entry/Universal.lean)
at every defending turn. For **each legal move** it checks at least
one reply that leaves the defender without a legal capture. These
replies are witnesses for rejecting proposed moves. The actual
attacking line only has to play one move per turn.
[Independent enumeration](checks/contact.py) checks 121 choices
for Black and 143 for White across the two lines.

This rules out [covering the first capture opportunities](SolveChess/Entry/Play.lean)
under this rule, even with perfect information about every resulting
game. The necessary condition on a winning attacker still holds.
The next defense search must allow an earlier quiet move away from
the plan **even when the opponent can deny a capture afterward**.
The question is how to certify a longer continuation from such a move.

```sh
lake build SolveChess.Entry.Rook --wfail
lake build SolveChess.Entry.Slow --wfail
lake build SolveChess.Entry.Center --wfail
lake build SolveChess.Entry.Result --wfail
lake env lean -j1 -M2048 -DwarningAsError=true checks/Entry.lean
uv run checks/contact.py
```

### Run the opening search

The [forward search](SolveChess/Forward.lean) tries to prove a win for
each side and a defense against each side. It can stop at one winning
certificate. A draw requires both defenses. At a choice it keeps one
successful move. At a required reply it needs evidence for every legal
move. The depth counts plies and the visit budget applies to each search.
Running out of either leaves the outcome open.

```sh
lake build opening --wfail
lake exe opening 5 100000
```

At nine plies with 15,000,000 visits available per search, all four
attempts returned unresolved. Visits count repeated work, including
transpositions. These are search measurements. They establish neither
an opening result nor a lower bound on the length of a forced win.

| Guarantee sought | Visits |
| --- | ---: |
| White forces mate | 9,261,042 |
| Black forces mate | 325,411 |
| Black prevents White from winning | 685,931 |
| White prevents Black from winning | 9,261,042 |

Pass moves in UCI notation to target a particular branch. The following
run starts with all 32 pieces after `1.e4 f6 2.d4 h6`. Each position
along the prefix has occurred once. The clock is zero on both boards.

| White plays 3.Qh5+ | Black's only reply is 3...g6, then White mates |
| --- | --- |
| ![Queen moves from d1 to h5, giving check.](docs/boards/opening-qh5.svg) | ![Queen captures on g6 with mate.](docs/boards/opening-qxg6.svg) |

```sh
lake exe opening 3 2000 e2e4 f7f6 d2d4 h7h6 > .lake/opening-proof.lean
lake env lean -j1 -M2048 -DwarningAsError=true .lake/opening-proof.lean
```

The executable prints Lean source. For an attack, `checkAttack`
verifies the target and checks each row separately against the entire
table. The export also proves the opening moves legal. A draw on a
supplied prefix needs a separate proof that the game was still live.
The [two-pawn replay](SolveChess/Duel/Route.lean) does this by showing
one possible continuation to mate. An unresolved run emits no solution.
The kernel checks the certificate without repeating the search.

The [checked branch](SolveChess/ForwardExamples.lean) excludes this
pair of replies from every non-losing Black strategy against those White
moves. It leaves Black free to deviate at either turn. No first move has
been settled.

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

### When does a pawn wall end the game?

**Lean proves a draw for a family of positions with all 16 pawns.**
One rank is full of alternating white and black pawns. Every pawn
faces an opposing pawn directly in front of it. Both kings stay behind
their own pawn rows. The only other pieces allowed are bishops on the
same square color as their own pawns. No legal en passant capture may
be available.

The [proof](SolveChess/Wall/Closed.lean) covers every legal move by
either player. The pawns cannot advance or capture. A king approaching
the wall meets a friendly pawn or steps into the attack of an enemy
pawn. A [bishop](SolveChess/Wall/Bishop.lean) cannot cross its own pawn
row on a diagonal. These facts still hold after every move, so there
is no possible sequence ending in mate. The game ends immediately
even though the pieces still have moves.

#### A reachable example and its exception

Two [legal games](SolveChess/Wall/Contrast.lean) from the opening reach
these boards in 55 plies. Both have Black to move, no castling rights,
a halfmove clock of zero and one occurrence of the current position.
White's last move is the difference that matters.

| From a3 to a4, automatic draw | From a2 to a4, Black can still play |
| --- | --- |
| ![Locked pawn wall with kings and bishops. Black has no en passant capture.](docs/boards/wall-closed.svg) | ![The same board with a live a3 target. Black can capture from b4 to a3.](docs/boards/wall-ep.svg) |

On the right, [nine of Black's ten legal moves](SolveChess/Wall/Choice.lean)
end the game in a draw. Only the en passant capture keeps it going.
Lean checks a continuation to mate after that capture. Both sides
cooperate in this continuation. Black can guarantee at least a draw,
and whether Black can force a win remains open.

| White to move one ply before closing the wall on the left |
| --- |
| ![White can play a4 to draw, or capture the pawn on b4 as shown.](docs/boards/wall-choice.svg) |

The clock is zero and this position has occurred once. White can
guarantee a draw with the pawn push. Why was play still legal up to
this point? The [reachability proof](SolveChess/Wall/Route.lean) checks
a different continuation starting with the marked capture. Two white
pawns can promote and mate can follow. That possibility rules out an
earlier dead position.

The [region checker](SolveChess/Wall/Bound.lean) recognizes eight
layouts covering four central ranks and both choices of square color.
`Wall.region.add` combines this rule with an existing pair of defenses.
The [forward search tests](checks/Wall.lean) find one-move defenses into
the region and check the proposed rows. The `opening` executable also
recognizes a closed wall before starting a search.

```sh
lake build SolveChess.Wall.Choice --wfail
lake env lean -j1 -M2048 -DwarningAsError=true checks/Wall.lean
```

### Can a perpetual force a draw with all 32 pieces?

**Yes.** After [18 moves by each player](SolveChess/Perpetual/Knights.lean),
White has 27 legal moves. One draws. Each of the other 26 lets
Black mate on the next move. The same choice comes back two plies
later, with 30 legal moves and just one that draws.

| White has to check | Black has only one reply |
| --- | --- |
| ![White to move at clock 0. The knight on a6 checks on c7.](docs/boards/perpetual-first.svg) | ![Black to move at clock 1. Only Kb8 is legal.](docs/boards/perpetual-second.svg) |
| **White must check again** | **Black must return** |
| ![White to move at clock 2. The knight returns from c7 to a6 with check.](docs/boards/perpetual-third.svg) | ![Black to move at clock 3. Only Ka8 is legal.](docs/boards/perpetual-fourth.svg) |

All four positions occur for the first time here. Neither side has
castling rights and there is no en passant target. The line is
`19.Nc7+ Kb8 20.Na6+ Ka8`. The knight on d6 covers b7 and c8.
When Black's king is on b8, the knight on a6 also covers c7.

| What if White plays `19.a3`? |
| --- |
| ![Black to play after a3. The knight on g4 can take f2 with mate.](docs/boards/perpetual-mate.svg) |

The pawn move resets the clock to zero. This is a first occurrence
with no castling rights or en passant target. White's own rook and
pawns block the king's escape. [Lean checks all 55 alternatives](SolveChess/Perpetual/Forced.lean).
In each case the knight on g4 mates on f2. It also proves that no
immediate or intended-move claim can replace either white check
on the first circuit.

The [general proof](SolveChess/Perpetual.lean) needs a set of
positions and one legal move at each that stays inside. Every
other legal move must allow the opponent to mate immediately.
This gives each side a strategy against arbitrary opposing play.
An earlier automatic draw or an opposing draw claim is harmless.
The draw holds at any clock and history for the four boards.
The claim timing below uses the particular history shown above.

| Plies played from the first board | What changes |
| ---: | --- |
| 4 | The first board occurs twice, at clocks 0 and 4. There is no repetition claim yet. |
| 7 | Black can declare the intended return to a8. Its destination has already occurred twice. |
| 8 | If Black plays the move, White can claim on the third occurrence. |
| 16 | If neither claims, the fifth occurrence automatically ends the game. |

[Lean replays all four circuits](SolveChess/Perpetual/Repetition.lean).
The [opening search can reuse all four positions](SolveChess/Perpetual/Bound.lean)
as proved stops. A forced win from the standard opening would
have to depart from the cooperative route on at least one of the
winning player's turns. We have no proof that either side can
force the game into this region.

The [search mode](SolveChess/Perpetual/Search.lean) follows a unique
move avoiding immediate mate at each position. It stops on a repeat,
a second surviving move, a lack of survivors or the position limit.
The generated file checks every deviation in the kernel. The command
below supplies just the route to the first board. The search finds
the checks, the king moves and the mating reply.

```sh
lake build opening SolveChess.Perpetual.Forced SolveChess.Perpetual.Repetition SolveChess.Perpetual.Bound --wfail
lake env lean -j1 -M2048 -DwarningAsError=true checks/Perpetual.lean
.lake/build/bin/opening --perpetual 4 \
  e2e3 b8c6 g1f3 c6e5 f1e2 e5g4 f3e5 c7c5 e5c6 b7b6 c6b4 c8b7 \
  b1c3 b7c6 c3b5 e7e5 e1g1 d8e7 g1h1 e8c8 f1g1 c8b8 e2f1 b8a8 \
  c2c3 g8f6 d1c2 f6h5 c2b1 h5f4 b5d6 h7h5 b4a6 h5h4 e3e4 h4h3 > .lake/perpetual.lean
lake env lean -j1 -M2048 -DwarningAsError=true .lake/perpetual.lean
uv run tools/test_board.py -v
```

### In the middlegame, try to prove that some differences do not matter

**This is where we need a discovery.** Even within one phase, quiet
moves can rearrange most of the pieces. One early pawn move can also
create a new position with almost the whole game still to play.
Here are three unfinished ideas worth trying to break.

1. **How much can we relax the pawn wall?** The first proof handles
   kings and bishops restricted to one square color per side. A rook
   might sacrifice itself to induce a pawn capture that opens a file.
   Separate the breaks that need a new defense from the moves that
   leave the barrier intact. A useful rule must cover all of them.
2. **Can we extend the [forced perpetual](#can-a-perpetual-force-a-draw-with-all-32-pieces)
   to a region with several safe moves?** Describe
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

The [two-pawn experiment](BOUNDS.md#two-pawns-on-one-file) proves
a draw. The lone-king and single-minor rules cut the certificate
to 22,105 rows. Pruning left [9,071 entries](SolveChess/Duel.lean).
Lean checked every entry and the start for each defense. It also
verified [a legal route](SolveChess/Duel/Route.lean) to the same
position with a different clock and history. Reaching the position
once leaves open all the other choices along the route.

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

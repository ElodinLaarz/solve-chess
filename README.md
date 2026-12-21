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

**[One defense could settle both colors.](ROADMAP.md#can-one-defense-cover-both-colors)**
If Black can draw or win after answering every first move with the
same double pawn push, White can use that defense too. White splits
the pawn move over two turns, then reverses ranks and colors. Lean
proves the equivalence on all eight files. Whether any file works
for the whole game remains open.

**[Can fifth replies share a continuation?](ROADMAP.md#can-fifth-replies-share-a-continuation)**
The combined book leaves 212,664 requests for a defense. Sharing
replies and reusing answers leaves 156,810. [Four new defenses](checks/loops.md)
bring that to **156,806** without changing the book. Some requests require
covering every opposing move. Finding a full-game defense for all of
them would settle the opening as a draw.

**[What is left after every sixth attack?](checks/sixth.md)**
Expanding the 46,340 White turns and retaining the Black turns gives
985,227 distinct requests with Black to move. A compiled Lean check
verifies 4,961 forced mates and 3,029 returns, leaving **977,237**.
For two pairs the kernel also proves that one move preserves the exact
game value and every alternative loses.

**[Which defenses can we reuse?](checks/reuse.md)**
We found 151 more independent defenses, including 11 forced wins.
The kernel checks both move orders. Another 9,385 requests can borrow
a retained answer and 890 can return after a reply. That leaves
**966,811** requests for full-game defenses in the fixed opening.

**[Can one defense cover many boards?](checks/cage.md)**
One proof of repeated queen checks applies to **585,349** distinct
placements of all 32 pieces replayed in both opening orders. It covers
13 of the 151 known defenses. Neither this rule nor a second rule with
two king escapes covers a remaining request.

**[Can a move without check force a win?](checks/threats.md)**
Searching for mating threats settled 40 more requests in both opening
orders, leaving **966,771**. A shared strategy for each color forces
mate within 13 plies on 29 pairs. The other 11 have full-game
defenses that can revisit earlier positions.

**[Can a longer line reach another defense?](checks/bridges.md)**
We proved 12 more forced wins in both opening orders, with deadlines
of up to 21 plies. Another 7,076 requests can use defenses for
retained positions after one or more replies. That leaves **959,683**
requests for the fixed opening. Whether all of them can be defended
is unknown.

**[Can one mating plan work on several boards?](checks/guided.md)**
Another 47 pairs have forced wins within 25 plies. Seven reuse a
plan from a different starting position. **959,636** requests
remain. On one pair, every defense allows the opponent to promote
and keep the original queen. Whether that wins is open.

**[Can checks force different lines back together?](checks/converge.md)**
Two more forced wins and a repeating defense settle three pairs.
Grouping checks with up to three surviving replies reduces another
1,444 requests to 673 new ones, leaving **958,862**. In one group,
a single defense at clock one would cover 15 opening pairs.

**[When must a winning player stop checking?](checks/allowance.md)**
Five more pairs have forced wins within 17 plies, leaving
**958,857** requests. On one pair, a player allowed one move
without check needs exactly 17 plies to force mate. Allowing
three such moves gives a win within 15.

**[Can we check one book from the first move?](checks/rejoin.md)**
We can return from 17,536 more starts to requests already on the
list. Choosing replies again avoids another 1,240. One replay
covers all 20 first moves and leaves **940,081 pairs**. A defense
in either move order would suffice for each pair. We can choose
the order separately for each one.

**[Can a player keep checking to secure a draw?](checks/compel.md)**
At the shared target that affects 13 first moves, any strategy
that guarantees a draw or better has a line where the player must
make three moves without check in 11 plies. Changing opening
replies avoids 138 other pairs, leaving **939,943** unresolved.

**[Can we avoid the forced promotion?](checks/intercept.md)**
Using 280 shared targets in place of 579 requests leaves 939,644
pairs. Two earlier knight captures avoid the only immediate forced
promotion at a cost of 39 more pairs. The revised book leaves
**939,683**. Every pair admits a move that prevents promotion
on the next turn. Whether each admits a full defense is open.

**[How many moves without check can a win require?](checks/nets.md)**
With that book fixed, we found wins in both move orders for 16
pairs. The mate deadlines range from 15 to 31 plies. This leaves
**939,667** pairs. On one pair,
every winning strategy has a line with at least four moves without
check, even if we remove the mate deadline.

**[How many requests can this search avoid?](checks/minimum.md)**
Rebuilding the opening avoids another 2,779 pairs. The search finds
two minimum lists of **936,888** requests for the current pool of
positions. They use identical replies. One list asks for a defense
against kingside castling where the other asks for a defense against
queenside castling. Other continuations could lower the count further.

**[Which requests affect the most first moves?](checks/shared.md)**
Withholding just two requests together leaves the search unable to
cover any first move. At one of these requests, any strategy that
guarantees at least a draw allows the opponent to force four moves
without check within nine plies. Both game values remain open.

**[What happens one move deeper?](checks/advance.md)**
We chose replies at all 12 requests tied for the greatest effect on
first moves. Of 387 possible attacks, four repeat other requests and
26 allow forced mate. The remaining 357 still need defenses. Replacing
the 12 requests with these 357 raises the total to **937,233** in
either opening list.

**[Can a checking move really stop promotion?](checks/delay.md)**
At eleven requests there is only one way to delay promotion.
After a recapture, the pawn can still take a rook and promote
to any piece. Changing earlier replies avoids all eleven and
leaves **937,305** requests with the twelve deeper replies.
Every remaining pair permits a way to prevent promotion for
two opposing turns. The full-game defenses remain open.

**[What if the defender has two checks?](checks/third.md)**
One remaining pair lets the defender hold off promotion for exactly
two turns. Lean checks both orders of the checks. Capturing the pawn
earlier adds three requests overall. Each of the **937,308** remaining
pairs passes the three-turn promotion test in both opening orders.

**[When does a mating plan survive a different history?](checks/branches.md)**
With the opening fixed, we proved 31 more wins in both orders. In 26,
the first move resets the clock, so the mate deadline holds on every
reachable, ongoing visit to that position key. In five, the opponent
can claim a draw after the same check from clock 98. This left 937,277 pairs.

**[Can one script win on different boards?](checks/scripts.md)**
We found 37 more forced mates in both orders. Two scripts cover nine
of these pairs. Once a script starts, only the opponent's moves
determine its choices. We checked every legal reply on each board.
This left 937,240 pairs.

**[Can checks bring play back into the book?](checks/chains.md)**
We reduced 65 requests to defenses already on the list. This left
937,175 pairs to defend. Separately, a shared script now has
just one unanswered escape in each of three more pairs. Lean proves
exactly what remains to justify the chosen move in both orders.

**[Can one queen move cover all three escapes?](checks/follow_up.md)**
Eight scripts force mate after 66 of the 90 legal replies in each
move order. Lean reduces the two prescribed moves to 23 distinct
defenses. This would replace three requests with 23, so we keep the
smaller list above.

**[What if several routes reach the same position?](checks/redirect.md)**
Changing a reply on one route can leave the old position reachable
on another. Changing replies together saved 9,466 requests. We then
proved 56 more wins in both move orders. **927,653 pairs still need
a full-game defense.** For six of the wins the same three-ply plan
works on every reachable arrival at clock zero.

**[Can we switch between opening books?](ROADMAP.md#can-we-switch-between-opening-books)**
Combining three books left **212,808** fifth-move requests. With the
opening fixed, we found ten forced mates, 22 more independent defenses and
112 returns to the book. That left 212,664 requests. A return depends on
the rest of the defense.

**[Can a fifth reply return to the book?](ROADMAP.md#can-a-fifth-reply-return-to-the-book)**
The earlier smaller book needed **290,170** fifth-move defenses.
We checked 4,229 returns and ten independent defenses, with one
overlap. The returns work if the remaining requests can be answered.
Every open fourth-move exit still has an unanswered attack.

**[Can checks alone answer every fifth move?](ROADMAP.md#can-checks-alone-answer-every-fifth-move)**
We classified **304,207** requests across the two revised books.
At 103 keys the defender can keep checking until mate or a return.
At every other key the opponent can break the run. In 24 of those
positions the defender can force mate by including a non-check.
This left 304,080 distinct requests before checking returns.

**[Can we rule out attacks before solving an exit?](ROADMAP.md#can-we-rule-out-attacks-before-solving-an-exit)**
Lean checked **1,754 fifth moves that lose by force** across 953
positions. At 18 exits, one move preserves the exact game value
and every alternative loses. The common value remains unknown.
Both players have been tested against every escape in these lines.

**[Can two exits share a defense after the attack?](ROADMAP.md#can-two-exits-share-a-defense-after-the-attack)**
A defense for **19,089 independent pairs** would suffice. Keeping all
earlier positions gives 19,743. Changing replies avoids 668 exits
and lets us derive 35 from other positions. The smaller plan still
has 361 material warnings. Keeping the material filter instead leaves
**19,537** pairs. These are conditional reductions of the proof.

**[Can repeated checks close an opening exit?](ROADMAP.md#can-repeated-checks-close-an-opening-exit)**
With both books unchanged, Lean proves defenses for two more
pairs, leaving **19,792 open pairs** in the smaller book. The
54 new plans give a draw or better for the defender. They cover
both move orders and include the first checking move.

**[When should two attacks stay separate?](ROADMAP.md#when-should-two-attacks-stay-separate)**
Changing the third and fourth replies together gives **19,794
paired exits**, down from 20,704. Lean proves why merging two attacks
to save one more key would allow forced mate. The combined players
cover 479 winning plans before adding the checking defenses.

**[How few continuations can the fourth replies leave?](ROADMAP.md#how-few-continuations-can-the-fourth-replies-leave)**
For the earlier compact book and its 26 proved exits, a successful
continuation table must cover at least **20,704 new keys**. Changing
the fourth replies brought the count down to that minimum while
avoiding immediate mate. Keeping the material filter requires 21,145
keys. Both candidates still need full-game defenses.

**[A non-check closes two more pairs.](ROADMAP.md#can-a-quiet-move-beat-every-sequence-of-checks)**
Changing earlier replies reduced the opening from 25,624 to 23,419
pairs. Keeping those replies fixed, we proved 26 pairs won for the
defending side, leaving 23,393 open before changing the fourth
replies. In two of the wins, Lean proves that checks alone cannot
force mate by the same deadline.
One player per color now handles all 378 verified counterattacks.

**[The earlier e-file defense closes branches by force.](ROADMAP.md#which-exits-can-we-close-for-the-whole-game)**
Lean verified 343 counterattacks in both colors, covering every
legal escape. Fourteen of the original 27,824 pairs are solved.
Changing earlier replies lets the defender avoid another 2,186.
Replaying the positions before and after each defending move in
both colors gives **2,360 live positions with a forced win** and
920 checkmates. The starting position remains open.

**[The finite search reaches the ninth attack.](ROADMAP.md#how-far-does-the-e-file-defense-hold)**
The original timed books cover four replies. The search found no
forced mate within five further attacks at any of their 20,523
distinct exits. Lean proves that the checks suffice and supplies
the players for both colors. The large computations still need
kernel replay.

**[A forced win must allow three moves without check in the first four turns.](ROADMAP.md#how-often-must-a-winning-player-stop-giving-check)**
Lean proves this from move one for either color. On some legal line
the attacker must play those three moves and still have a winning
continuation. The result places no deadline on the win.
In a [separate search for the first check](ROADMAP.md#how-soon-can-a-player-force-a-single-check),
White can force one by turn five. Black can be kept from checking
through turn seven. An independent replay verifies White's exact
deadline under the legal-move test.

**[The defender can win in 289 pairs of opening positions.](ROADMAP.md#can-the-defender-finish-the-game-instead)**
Lean verifies both move orders and the winning players. With these
counterattacks and a new selection of replies, the d-file experiment
leaves [29,930 open pairs](ROADMAP.md#how-small-can-this-reply-table-get).
That is the minimum for these particular internal rows. Proving a
defense on one side of each pair would cover both colors.

**[A live position with all 32 pieces is a proved draw.](ROADMAP.md#can-a-perpetual-force-a-draw-with-all-32-pieces)**
White must keep checking. All 55 alternatives on the first circuit
allow mate in one. Lean verifies the route from the opening, both
strategies and the draw by fivefold repetition if neither side claims.
The route requires cooperation. The new `opening --perpetual` mode
finds the cycle and exports a proof.

**[Neither side can force mate by its fifth move.](ROADMAP.md#how-soon-could-a-forced-win-end)**
Lean checked both defenses from move one. An [independent replay](ROADMAP.md#does-the-player-survive-a-sixth-attack)
also found replies that survive turn six. Lean verifies that extension
in [four branches](ROADMAP.md#what-can-go-wrong-one-turn-later).
The general sixth-turn proof and the full game remain open.

**[A winning attacker can avoid offering any return.](ROADMAP.md#which-repetitions-can-an-attack-allow)**
If either side can force a win, it can do so without letting the
defender restore any earlier position. Applying that rule after
four defensive replies leaves 61,047 positions to test across the
two openings. [Reusing positions from other branches](ROADMAP.md#can-defenses-reuse-positions-from-another-line)
changes the replies and leaves 60,554 positions. We checked coverage.
Their game values remain open.

**[A forced win must survive losing a piece.](ROADMAP.md#must-a-winning-player-give-up-a-piece)**
For either color Lean proves that a winning strategy from move one
must allow the defender to capture. On this line every legal capture
at the first opportunity must leave a win for the attacker, now with
15 pieces against 15 or 16. We count kings and pawns.

**[Either side can force a capture by its third move.](ROADMAP.md#how-soon-can-the-defender-take-a-piece)**
That deadline is sharp. The opponent can force a choice between
waiting and [giving up a knight, bishop or queen for a pawn](ROADMAP.md#can-a-player-force-a-clean-capture-that-quickly).
The value of the exchange remains open.

The earlier defense based on waiting with a rook loses.
[By move seven on some line](ROADMAP.md#can-any-immediate-capture-threat-rescue-the-plan),
any non-losing strategy must play a different quiet move even though
the opponent can still deny a capture.

[The earlier capture proof](ROADMAP.md#can-the-defense-last-until-a-capture)
also rules out every defense that insists on restoring the specified
knight formation until a capture, even with unrestricted play afterward.
Changing only captures that lead to proven losses
[cannot rescue the countercheck policy](ROADMAP.md#can-we-fix-the-defense-by-replacing-losing-captures).
One attack leads to a verified 24-piece win against all 16 replies.

**[A pawn wall can end the game with 20 pieces still on the board.](ROADMAP.md#when-does-a-pawn-wall-end-the-game)**
Lean proves that no legal sequence can reach mate in a family of locked
positions. Two games from the opening reach the same piece placement,
turn and clock. One is an automatic draw. The other still permits
checkmate because Black can capture en passant.

The [history reduction](HISTORY.md) explains why the opening search can
use only the position and halfmove clock. The [research plan](PLAN.md)
describes experiments to test whether our methods can scale.

**[A proposed solution can be checked one position at a time.](BOUNDS.md)**
A table gives each position a bound on the last halfmove clock at which
a side still wins. Lean proves that a table passing a local check is
correct. The strategies play from the table without searching.

[Search forward from the opening](ROADMAP.md#run-the-opening-search) with
`lake exe opening 5 100000`. It tries one attack and one defense for
each side. A finished proof can be replayed in the kernel. An unresolved
search gives no verdict on the game.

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

**Lean proves a draw for [two opposing d-pawns](BOUNDS.md#two-pawns-on-one-file).**
The kernel checked 3,905 positions for Black's defense and 5,166 for
White's. The proof works with any clock and history at this position.
It includes a game from the opening that reaches it after 42 plies.
Either player could have chosen other moves along the way.

Run `lake build SolveChess.Duel.Proof --wfail` to check both defenses
and play the first two moves. This separate build takes several minutes.
The faster `lake exe endings check-duel` tests the data in compiled code.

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
| [Pawn walls](SolveChess/Wall/Closed.lean) and [bounds](SolveChess/Wall/Bound.lean) | Permanent barriers as stopping conditions for both defenses |
| [Two routes](SolveChess/Wall/Contrast.lean) and [the remaining choice](SolveChess/Wall/Choice.lean) | Same placement, different terminal status and only one move that can continue the game |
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
| [ExactComplete](SolveChess/ExactComplete.lean) | The converse for exact tables covering every legal successor |
| [OpeningCertificate](SolveChess/OpeningCertificate.lean) | Check a proposed solution, prove reachability of a winning branch and refute a strategy |
| [Frontier](SolveChess/Frontier.lean) | Search up to previously checked defenses and verify new rows against them |
| [Horizon](SolveChess/Horizon.lean) and [Result](SolveChess/Horizon/Result.lean) | Lower bounds on the time needed to force mate from the opening |
| [Join](SolveChess/Horizon/Join.lean) and [Cuts](SolveChess/Horizon/Cuts.lean) | Transfer play to checked defenses after a fixed number of plies and check transposed paths |
| [Extend](SolveChess/Horizon/Extend.lean) | Test one more defensive move and all attacking replies at each endpoint |
| [Shelter](SolveChess/Shelter/Play.lean) and [Result](SolveChess/Shelter/Result.lean) | Prove king safety on partially specified boards and rule out forced mate by either fourth move |
| [Fifth](SolveChess/Fifth/Result.lean) and [player](SolveChess/Fifth/Join.lean) | Prove both fifth-turn bounds and play through the opening with an arbitrary continuation |
| [Return rule](SolveChess/Horizon/Direct.lean), [coverage](SolveChess/Horizon/Requests.lean) and [application](SolveChess/Fifth/Reduced.lean) | Reduce both openings to one clock per retained position |
| [Replies](SolveChess/Horizon/Replies.lean) | Check an opening table containing only attacking turns and reconstruct the defensive replies |
| [Counterattacks](SolveChess/Horizon/CounterPlay.lean) and [opening wins](SolveChess/Reflect/QueenResult.lean) | Play forced mates from 578 reachable positions |
| [Packing](SolveChess/Horizon/Packing.lean) | Prove when a fixed set of internal rows needs a minimum number of exits |
| [E-file opening](SolveChess/Reflect/Develop.lean), [deadline](SolveChess/Reflect/Deadline.lean) and [players](SolveChess/Reflect/Play.lean) | Use the earliest turn of each position to play both finite defenses |
| [First move](SolveChess/Reflect/FinishFirst.lean), [counterattacks](SolveChess/Reflect/GuardResult.lean) and [defense](SolveChess/Reflect/Protected.lean) | Force mate from a fresh start or defend either color at any clock inside the checked trees |
| [Combining defenses](SolveChess/Reflect/OpeningReplay.lean) and [alternative replies](SolveChess/Reflect/Alternatives.lean) | Reuse a verified continuation from another book or change a losing reply |
| [Exits](SolveChess/Reflect/ReachExit.lean), [checking attacks](SolveChess/Reflect/Pressure.lean) and [opening proof](SolveChess/Reflect/EarlyResult.lean) | Follow the same winning strategy until the defender forces a given number of moves without check |
| [Mate rule](SolveChess/Horizon/Close.lean) and [verified lines](SolveChess/Reflect/LineResult.lean) | Rule out king escapes, captures and blocks in 298 reachable positions |
| [Reflection](SolveChess/Reflect/Bounds.lean), [opening equivalence](SolveChess/Reflect/Criterion.lean) and [table](SolveChess/Reflect/Table.lean) | Construct both defenses from one set of clock bounds against White |
| [Perpetual](SolveChess/Perpetual.lean), [search](SolveChess/Perpetual/Search.lean) and [knights](SolveChess/Perpetual/Knights.lean) | Discover a forced cycle and solve a live 32-piece game |
| [Continuation](SolveChess/Horizon/Continuation.lean) and [extension](SolveChess/Horizon/Extra.lean) | Determine when a bounded player has a non-losing continuation and how to check another turn |
| [Forced replies](SolveChess/Horizon/Sequence.lean) and [two checks](SolveChess/Fifth/Diagonal.lean) | Prove unique defenses through the sixth attack in two reachable games |
| [File checks](SolveChess/Fifth/FileCheck.lean) | Verify two more forced wins and the replies that avoid them through turn six |
| [Capture deadlines](SolveChess/Tempo/Result.lean) | Prove both players can force a capture by their third move and neither can do so earlier |
| [Contact](SolveChess/Contact/Necessary.lean) and [continuations](SolveChess/Contact/Criterion.lean) | Defend to a capture and reduce each remaining game to a position at clock zero |
| [Restricted defenses](SolveChess/Contact/Choice.lean) and [counterchecks](SolveChess/Contact/Counter.lean) | Rule out a family of strategies and identify two open 30-piece games |
| [Replacing losing captures](SolveChess/Contact/Preserve.lean) and [limits](SolveChess/Contact/Limit.lean) | Preserve successful defenses, exclude every such revision of two failed policies and solve a 24-piece game |
| [Losing a piece](SolveChess/Entry/Necessary.lean) and [the limit of immediate threats](SolveChess/Entry/Result.lean) | Prove a forced win must survive losing a piece and a non-losing defense must deviate early |
| [Shelter cuts](SolveChess/Shelter/Cuts.lean) | Check continuation requests after two successive opening policies |
| [Forward](SolveChess/Forward.lean) | Search for attacks and defenses under explicit depth and node limits |
| [ForwardExamples](SolveChess/ForwardExamples.lean) | A forced mate from a legal four-ply prefix and a restriction on Black's opening strategy |
| [PawnDefense](SolveChess/PawnDefense.lean) | A kernel-checked draw from the 251-row defense exported by the endgame solver |
| [Minor](SolveChess/Minor.lean) | Dead positions with kings and at most one minor, and bounds for both sides |
| [MaterialDraw](SolveChess/MaterialDraw.lean) | Play from two checked defenses that stop at material rules |
| [Prune](SolveChess/Prune.lean) | Remove unnecessary rows from a proposed defense |
| [Bands](SolveChess/Bands.lean) | A checker for groups of positions that differ only in the king squares |
| [Support](SolveChess/Support.lean) and [SparseBands](SolveChess/SparseBands.lean) | Check moves and full position keys using lists that include every occupied square |
| [Duel](SolveChess/Duel.lean) and [Duel.Proof](SolveChess/Duel/Proof.lean) | A two-pawn draw and playable defenses, including after [legal exchanges from the opening](SolveChess/Duel/Route.lean) |
| [TableIndex](SolveChess/TableIndex.lean) | A hash index for tables that needs no proof |
| [FastMoves](SolveChess/FastMoves.lean) | A faster legal move generator proved to list the reference moves once each, in another order |
| [Replay](SolveChess/Replay.lean) | Certificates as search trees of position codes, with entry checks the kernel can run and their soundness |
| [ReplayExamples](SolveChess/ReplayExamples.lean) | The queen ending replayed from trees, and four damaged trees that are rejected |
| [Examples](SolveChess/Examples.lean) | Verified mate and draw strategies, move counts, castling, en passant, promotions, stalemate, dead positions, and draw rules |

Run the proofs and examples with the pinned Lean toolchain. The project
has no external Lean dependencies.

```sh
lake build --wfail
```

The [research checks](PLAN.md#reproduce-the-checks) include the safety
theorem, move counts and an optional comparison against python-chess.

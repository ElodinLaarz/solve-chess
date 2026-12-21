# What if the defender has two checks?

**One pair in the [previous opening](delay.md) passes the two-turn
test but allows a forced promotion on the third turn.** The defender
can postpone promotion twice by giving check. The attacker can take
both checking pieces, in either order, then take a rook and promote.

Capturing the pawn earlier avoids this pair. The change costs three
requests overall. After the [twelve deeper replies](advance.md),
**937,308 pairs** still need a full-game defense. In both opening
orders every pair permits a way to prevent promotion for three
opposing turns. This leaves the result of the game open.

## Why two turns are possible

| Black to move | White to move |
| --- | --- |
| ![Black can give check with Qh4+.](../docs/boards/third-queen.svg) | ![White can give check with Qh5+.](../docs/boards/third-queen-split.svg) |
| 1.f4 e5 2.Nf3 Bb4 3.f5 Be7 4.f6 Bb4 5.fxg7 | 1.e3 f5 2.e4 Nf6 3.Bb5 f4 4.Be2 f3 5.Bb5 fxg2 |

Of 31 legal moves in each position, 29 allow immediate promotion.
The other two are checks by the queen and the bishop. Give the queen
check first. Against **every** legal response, the bishop can then
give check and prevent promotion for another turn.

The diagrams below show the attacker's choice to take the queen.

| Black to move after 5...Qh4+ 6.Nxh4 | White to move after 6.Qh5+ Nxh5 |
| --- | --- |
| ![Only Bxd2+ delays promotion.](../docs/boards/third-bishop.svg) | ![Only Bxd7+ delays promotion.](../docs/boards/third-bishop-split.svg) |
| 6...Bxd2+ 7.Bxd2 | 7.Bxd7+ Bxd7 |

## Why a third turn is impossible

Starting with the bishop check also allows the attacker to take
the checking piece. Now the queen check is the only delay.

| Black to move after 5...Bxd2+ 6.Bxd2 | White to move after 6.Bxd7+ Bxd7 |
| --- | --- |
| ![Only Qh4+ delays promotion.](../docs/boards/third-knight.svg) | ![Only Qh5+ delays promotion.](../docs/boards/third-knight-split.svg) |
| 6...Qh4+ 7.Nxh4 | 7.Qh5+ Nxh5 |

Both sequences reach the same board in each column. The histories
differ in which check came first. Lean checks both histories.

| Black to move after 7.Bxd2 or 7.Nxh4 | White to move after 7...Bxd7 or 7...Nxh5 |
| --- | --- |
| ![White threatens to capture the h8 rook.](../docs/boards/third-final.svg) | ![Black threatens to capture the h1 rook.](../docs/boards/third-final-split.svg) |

Every one of the 20 legal replies allows the pawn to capture the
rook on h8 or h1 and promote to a queen, rook, bishop or knight.
The attacker's original queen survives on d1 or d8.

The [kernel proofs](Third.lean) establish the [deadline](../SolveChess/Reflect/Third.lean)
for any defending strategy with an outcome guarantee. The attacker
can reach a point where that guarantee must still hold after each
of the four promotions. The proofs account for legal draw claims.
Cooperative lines to mate show that play can continue. They do
not establish a forced win.

## Capture one move earlier

| Black to move | White to move |
| --- | --- |
| ![Black can capture on f6.](../docs/boards/third-early.svg) | ![White can capture on f3.](../docs/boards/third-early-split.svg) |
| 1.f4 e5 2.Nf3 Bb4 3.f5 Be7 4.f6 **Nxf6** | 1.e3 f5 2.e4 Nf6 3.Bb5 f4 4.Be2 f3 **5.Nxf3** |

The knight takes the pawn before it reaches the seventh rank.
The theorem `replacement` gives an exact condition for using the
capture in both orders. Each of 23 attacks needs a full-game
defense in at least one order. The order can vary by attack.

One attack reaches a key already in the book, with a lower clock.

| Black to move | White to move |
| --- | --- |
| ![Earlier request after Nf3, clock one.](../docs/boards/third-one.svg) | ![Earlier request after Nf6, clock one.](../docs/boards/third-one-split.svg) |
| 1.f4 e5 2.g3 Bb4 3.f5 Be7 4.f6 Nxf6 5.Nf3 | 1.e3 f5 2.e4 g6 3.Bb5 f4 4.Be2 f3 5.Nxf3 Nf6 |
| ![New request after g3, clock zero.](../docs/boards/third-zero.svg) | ![New request after g6, clock zero.](../docs/boards/third-zero-split.svg) |
| 1.f4 e5 2.Nf3 Bb4 3.f5 Be7 4.f6 Nxf6 5.g3 | 1.e3 f5 2.e4 Nf6 3.Bb5 f4 4.Be2 f3 5.Nxf3 g6 |

The upper row has halfmove clock one because the knight moved last.
In the lower row the pawn moved last, so the clock is zero. The book
keeps the stricter clock-zero request. All other diagrams on this
page have clock zero. Both sides retain both castling rights, and
there is no en passant target. No key repeats within any history,
and no arrow leads to a key that occurred earlier in that game.

## What changed in the opening

The revised opening uses all 23 requests from the knight capture.
One replaces the earlier request at the same key. The other 22 add
new keys. Changing replies avoids 19 old keys, including the forced
promotion, for a net increase of three.

| Outstanding requests | Previous opening | Revised opening |
| --- | ---: | ---: |
| Minimum in the candidate pool | 936,960 | 936,963 |
| With twelve deeper replies | 937,305 | 937,308 |

The [minimum search](minimum.md) removes the forced promotion from
939,952 candidates and adds 22 new keys. Of 939,973 candidates,
936,951 are individually necessary. Twelve disjoint pairs each
require at least one more request. The two lists attaining this
bound differ only in the [castling choice](minimum.md#why-are-there-two-choices).
The minimum applies only to this pool and its clock rules.

We replayed the first minimum. [Compiled Lean](../Reuse.lean) and
the [independent audit](reuse_audit.py) check 708,531 replies against
5,728,437 attacks from 310,345 distinct attacking positions. The replay
covers all 20 first moves. The twelve deeper replies still replace
twelve requests with 357 after accounting for 26 forced wins.

The [three-turn test](../SolveChess/Reflect/Twice.lean) lets each
defensive move depend on the preceding attack. For example, if no
White pawn is beyond the fourth rank after Black moves, no White
pawn can promote on the next three turns. A double push can start
only on the second rank. When the rank bound does not suffice, the
checker looks for an immediate promotion before searching any deeper.
It tries moves by advanced pawns first and still requires an answer
to every legal attack.

Lean proves that passing the test suffices in both opening orders.
[Compiled Lean](../FreshPairs.lean) runs it on the full list. The
[C++ search](delay.cpp) independently checks promotion over three
turns and, separately, mate or promotion over two. The three-turn
test permits lines that end in mate. Passing it discharges **zero**
full-game requests.

## Can the deeper replies return to the book?

At the 357 outstanding attacks we tried all 11,318 legal replies.
The [generator](advance.py) checks that the move sets correspond in
both orders. We added every resulting path to the pool and let the
[return search](rejoin.cpp) try the moves together. It found no
return that covered every opposing response at the required clocks.
This result is specific to the search pool. Further replies or
independent defenses could change it.

Allowing **one uncovered response** gives 13 candidate checks across
11 of the 357 requests. The other answers can rely on the current
book in the search. Each candidate still needs a checked plan for
all its branches, including the missing response.

## Reproduce the results

With `chess==1.11.2` installed, run `bash checks/third.sh python3`
for the CI sample. It checks both histories of the example in the
kernel, verifies that the two-turn test passes and the three-turn
test fails, and checks the 23 requests after the capture.

For the full replay, first run the [previous opening checks](delay.md#reproduce-the-results),
including `delay_minimum.sh`. Then run these commands from the
repository root.

```sh
bash checks/third.sh python3 .lake/delay
bash checks/advance.sh python3 .lake/third/remaining.tsv
book=.lake/advance/full0/remaining.tsv
.lake/build/bin/freshPairs --three "$book"
.lake/third/search "$book" 2 --third
.lake/third/search "$book" 2
```

The last three commands check 937,308 pairs. For parallel replay
the Lean command can run on disjoint line ranges of the same file.
To repeat the return search, keep the same book and extend the pool.

```sh
cat .lake/third/pool.txt .lake/advance/full0/replies.txt > .lake/third/extended.txt
.lake/minimum/search "$book" .lake/third/extended.txt > .lake/third/returns.txt
test ! -s .lake/third/returns.txt
.lake/minimum/search --expand "$book" .lake/third/extended.txt 4 > .lake/third/short.txt
tr -d '\r' < .lake/third/short.txt | grep -Fxf .lake/advance/full0/replies.txt > .lake/third/near.txt
wc -l < .lake/third/near.txt
sed 's/ [^ ]*$//' .lake/third/near.txt | LC_ALL=C sort -u | wc -l
```

The final two counts are 13 moves and 11 distinct paths before the move.

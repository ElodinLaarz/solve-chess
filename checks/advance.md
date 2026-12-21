# What happens one move deeper?

Each of [twelve requests](advance.tsv) affects 15 first moves in the
[current search](shared.md). We kept the opening fixed up to these
requests, chose a reply at each and checked every legal answer in
both move orders. We call each opposing move an attack, even if it
gives no check and takes no piece.

**The twelve replies all work in both orders if and only if each of
357 remaining pairs has a defense in at least one order.** The order
can vary from pair to pair. A defense here means a strategy that
guarantees at least a draw for the rest of the game.

| Step | Number of pairs |
| --- | ---: |
| Legal attacks after the chosen replies | 387 |
| Distinct requests after sharing four attacks | 383 |
| Requests with a verified forced mate for the defender | 26 |
| Still need a defense | **357** |

Either [minimum list](minimum.md) can use this substitution. Each
list grows from 936,888 to **937,233** requests, an increase of 345.
All 936,876 other rows stay in order and retain their original clocks.
The extra requests buy one more full move on these lines. The 26
wins start after particular attacks. Whether all twelve replies work
remains open, as does the value of the initial position.

## Two of the twelve choices

These are the [two requests](shared.md) that together affect all 20
first moves. The arrows show the chosen moves. The right column starts
with White's e-pawn taking two turns to reach e4. The opposing first
move occurs between those two turns.

| Black to move | White to move |
| --- | --- |
| ![Black can retreat the bishop to a5.](../docs/boards/advance-bishop.svg) | ![White can retreat the bishop to a4.](../docs/boards/advance-bishop-split.svg) |
| 6...Ba5, en passant target g3 before the move | 7.Ba4, target g6 |
| ![Black can play d6 with the knight on d4.](../docs/boards/advance-knight.svg) | ![White can play d3 with the knight on d5.](../docs/boards/advance-knight-split.svg) |
| 6...d6, en passant target f3 before the move | 7.d3, target f6 |

The bishop retreat allows 29 attacks in each order. The pawn move
allows 33. Each diagram above has clock zero. Throughout this page
both sides retain both castling rights, no en passant capture is
legal and no position key repeats within a history. None of the
arrow destinations has occurred previously in its game.

## Four attacks lead to one request

In this example the g-pawn and h-pawn can advance in either order.
Each column shows the same piece placement twice. The last pawn
move determines the en passant target.

| Black to move | White to move |
| --- | --- |
| ![Last move h4, target h3.](../docs/boards/advance-h.svg) | ![Last move h5, target h6.](../docs/boards/advance-h-split.svg) |
| 6.g4 Ba5 7.h4, target h3 | 6...g5 7.Ba4 h5, target h6 |
| ![Last move g4, target g3.](../docs/boards/advance-g.svg) | ![Last move g5, target g6.](../docs/boards/advance-g-split.svg) |
| 6.h4 Ba5 7.g4, target g3 | 6...h5 7.Ba4 g5, target g6 |

All four clocks are zero. Because the en passant targets cannot
be used, both paths in each column have the same repetition key.
Two further paths reach this same pair, saving three requests in
all. Another pair of paths saves the fourth request.

## A forced mate within five plies

| Black to move | White to move |
| --- | --- |
| ![Black can give check by capturing on h4.](../docs/boards/advance-five.svg) | ![White can give check by capturing on h5.](../docs/boards/advance-five-split.svg) |
| 7...Qxh4+ | 8.Qxh5+ |
| 8.Kf1 Qf2# | 8...Kf8 9.Qf7# |
| 8.Rxh4 f2+ 9.Kf1 fxg1=Q# | 8...Rxh5 9.f7+ Kf8 10.fxg8=Q# |

Both clocks are two and neither position has an en passant target.
Moving the king allows mate on the next move. Taking the queen
allows the f-pawn to promote with mate. Those are the only two
legal responses to the check. Across the 26 wins, 11 strategies
mate within one ply, 14 within three and one within five. These
are upper bounds for the recorded strategies.

## What Lean verifies

The [general theorem](../SolveChess/Reflect/AdvanceBook.lean)
applies to a list of replies. For each attack we can retain the
request, supply a winning strategy for the defender, or refer to
a retained request. A shared request must match the position key
and halfmove clock in each order. Both histories must have no
repeated keys. Requiring the destination to be retained prevents
two unproved requests from discharging each other.

The [input](advance.tsv) gives the clock, direct path, chosen move
and a cooperative line to mate, separated by tabs. The cooperative
line only checks that the game is still live after the move.
The [generator](advance.py) groups attacks by repetition key and
checks their clocks. It also exports the separate forced wins and
the mapping from the twelve replies to these proofs.

The Lean kernel checks the [equivalence and counts](Advance.lean)
for this batch, including the legal moves, actual histories,
shared requests and links to the [winning strategies](Guided.lean).
The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

We also ran a [material test](../SolveChess/Reflect/Exchange.lean).
At each of the 357 remaining requests, in each order, the defender
has a legal move with all three properties below.

1. The defender has at least as much material after the move, counting
   pawns as 1, knights and bishops as 3, rooks as 5 and queens as 9.
2. The opponent cannot immediately promote or give mate.
3. If an opposing move takes the material lead, the defender can
   recapture on that move's destination and restore at least equality.

Lean proves the specification of this test. Compiled Lean and
python-chess evaluate it independently. A later attack could still
win, so the test discharges **zero** full-game requests.

## Reproduce the checks

With `chess==1.11.2` installed, run `bash checks/advance.sh python3`.
The [CI script](advance.sh) regenerates all 26 wins and tests the
twelve replies. Removing a single required continuation makes both
[compiled Lean](../Reuse.lean) and the [Python audit](reuse_audit.py)
reject the plan.

After the [full minimum search](minimum.md#reproduce-the-results),
use both lists to check the substitution in context.

```sh
out=.lake/minimum/full
bash checks/advance.sh python3 "$out/omit0.out" "$out/omit1.out"
```

The script appends 383 distinct requests to each input, then
discharges 38 rows in the replay. Those are the twelve original
requests and the 26 wins. It checks every remaining row against
the expected list and compares the generated Lean books. The
results are in `.lake/advance/full0/remaining.tsv` and
`.lake/advance/full1/remaining.tsv`.

To check the selection of the twelve requests, run the
[full removal scans](shared.md#what-the-replays-establish) first.
Then compare both scans to the input file.

```sh
out=.lake/minimum/full
cut -f1,2 checks/advance.tsv | tr -d '\r' | LC_ALL=C sort > "$out/expected-12.tsv"
for choice in omit0 omit1; do
    tr -d '\r' < "$out/$choice.impact.tsv" | awk -F'\t' '$1 >= 15' |
        cut -f2- | LC_ALL=C sort | cmp - "$out/expected-12.tsv"
done
```

# Can a check stop promotion?

**Eleven requests let the defender delay promotion by exactly one
turn.** Each has just one legal move that prevents an immediate
promotion. It gives check. After a particular recapture, every
legal defense allows the opponent to take a rook and promote to any
of the four pieces, keeping the original queen.

We changed the opening to avoid all eleven. The new list costs 72
more requests. All its positions admit a way to prevent promotion
on the next two opposing turns, in either move order.

| Outstanding requests for a full-game defense | Earlier opening | Revised opening |
| --- | ---: | ---: |
| [Minimum in the search pool](minimum.md) | 936,888 | 936,960 |
| [With the twelve deeper replies](advance.md) | 937,233 | **937,305** |

The eleven promotions are forced from the listed positions. The
initial position does not force the defender to enter them. A
promotion alone does not establish who wins. The game values of
the eleven pairs and the initial position remain open.

## The only delay

| Black to move | White to move |
| --- | --- |
| ![Only Bxd2+ prevents immediate promotion.](../docs/boards/delay-check.svg) | ![Only Bxd7+ prevents immediate promotion.](../docs/boards/delay-check-split.svg) |
| 1.h4 e5 2.h5 Bb4 3.h6 Qg5 4.e3 Qd8 5.hxg7 | 1.e3 h5 2.e4 h4 3.Bb5 h3 4.Qg4 e6 5.Qd1 hxg2 |

Of 31 legal moves, 30 allow the opponent to promote immediately.
The remaining move captures a pawn with check. The opponent can
capture the bishop in return.

| White to move after 5...Bxd2+ | Black to move after 6.Bxd7+ |
| --- | --- |
| ![White can answer with Bxd2.](../docs/boards/delay-recapture.svg) | ![Black can answer with Bxd7.](../docs/boards/delay-recapture-split.svg) |
| 6.Bxd2 | 6...Bxd7 |

Now all 23 legal replies allow the promotion capture. The diagrams
below show one reply and the promotion to a queen.

| White to move after 6...Nf6 | Black to move after 7.Nf3 |
| --- | --- |
| ![White can take the h8 rook and promote.](../docs/boards/delay-rook.svg) | ![Black can take the h1 rook and promote.](../docs/boards/delay-rook-split.svg) |
| 7.gxh8=Q+ | 7...gxh1=Q+ |

The clocks in the first two rows of diagrams are zero. The knight
moves raise them to one. Throughout this page both sides have both
castling rights, there is no en passant target, and no key has
occurred twice within a history. None of the proposed destinations
has occurred earlier in its game.

## Capture the pawn earlier

In the new opening, a knight takes the pawn before it reaches the
seventh rank. Both clocks are zero.

| Black to move | White to move |
| --- | --- |
| ![Black can play Nxh6 instead of Qg5.](../docs/boards/delay-capture.svg) | ![White can play Nxh3 instead of Qg4.](../docs/boards/delay-capture-split.svg) |
| 1.h4 e5 2.h5 Bb4 3.h6 **Nxh6** | 1.e3 h5 2.e4 h4 3.Bb5 h3 **4.Nxh3** |

The [thirteen proposed captures](captures.tsv) allow 297 attacks.
Two attacks share a position key. Here are both ways to get there.

| Black to move | White to move |
| --- | --- |
| ![Last move e3, halfmove clock zero.](../docs/boards/delay-clock-9.svg) | ![Last move e6, halfmove clock zero.](../docs/boards/delay-clock-9-split.svg) |
| 1.h4 e5 2.Nh3 Bb4 3.h5 Qf6 4.h6 Nxh6 5.e3 | 1.e3 h5 2.e4 Nh6 3.Bb5 h4 4.Qf3 h3 5.Nxh3 e6 |
| ![Last move Nh3, halfmove clock one.](../docs/boards/delay-clock-6.svg) | ![Last move Nh6, halfmove clock one.](../docs/boards/delay-clock-6-split.svg) |
| 1.e3 e5 2.h4 Bb4 3.h5 Qf6 4.h6 Nxh6 5.Nh3 | 1.e3 e6 2.e4 h5 3.Bb5 h4 4.Qf3 h3 5.Nxh3 Nh6 |

The top row has clock zero because the pawn moved last. The bottom
row has clock one because the knight moved last. A defense at zero
can serve both arrivals. Using the clock-one request alone left an
attack uncovered in the replay.

## What the proofs cover

The [eleven examples](delay.tsv) record the halfmove clock, original
path, delaying check, recapture and the square of the promoting
side's original queen. For each example and each move order, Lean's
kernel proves [Delayed](../SolveChess/Reflect/Delay.lean). Every
strategy with any outcome guarantee has to keep the same guarantee
after each promotion. The proof includes the actual history and
checks for legal draw claims. Cooperative paths to mate establish
that the intermediate positions are live.

| Cases in each move order | Count |
| --- | ---: |
| Legal first defenses | 333 |
| Defenses allowing immediate promotion | 322 |
| Unique delaying checks, one per pair | 11 |
| Legal defenses after the chosen recaptures | 245 |

All four promotion pieces work in each of the 322 immediate and 245
delayed cases. The [Python audit](delay.py) replays both histories
independently. The kernel checks the proof for each example using
only `propext`, `Classical.choice` and `Quot.sound`.

The [two-turn test](../SolveChess/Reflect/Twice.lean) asks whether
there is a legal move preventing promotion on the next opposing turn
and, for every response, a way to prevent it again if play continues.
The defender may choose the second move after seeing the response.
If White has no pawn beyond the fifth rank after Black's move, the
geometry of pawn moves already suffices. A double push starts on the
second rank. For closer pawns the checker can enumerate the moves.
Lean proves this test sound for both histories and [compiled Lean](../FreshPairs.lean)
runs the test on the full list. The [separate C++ search](delay.cpp)
also rejects lines that allow mate during those two turns.

## What the change costs

Keeping one request per new key gives 296 candidates. The revised
opening uses 282 of them and avoids 210 old requests, including all
eleven forced promotions. The other fourteen new candidates are
unused. The [Lean replay](../Reuse.lean) and [independent audit](reuse_audit.py)
check 708,531 replies against 5,728,429 attacks from 310,345 distinct
opposing turns, covering all 20 first moves.

We also restored the previously unused candidates and reran the
[minimum search](minimum.md). Starting with 939,667 requests, removing
the eleven forced promotions and adding 296 gives 939,952 candidates.
The search finds 936,948 individually necessary requests and twelve
disjoint pairs that each require at least one member. Only two lists
attain the resulting lower bound of 936,960. One matches the replayed
list exactly. The other changes only the [castling choice](minimum.md#why-are-there-two-choices).
Both use identical opening replies. Removing both alternatives leaves
an uncovered attack.

The lower bound is a C++ calculation in this particular pool of moves,
positions and clock rules. It says nothing about the minimum size of
a proof for the full game. Replaying the [twelve deeper replies](advance.md)
on the first revised list replaces twelve requests with 357. The 26
forced wins still apply. None of the remaining 937,305 requests
requires allowing promotion within two opposing turns.

## Reproduce the results

With `chess==1.11.2` installed, run `bash checks/delay.sh python3`.
The [CI script](delay.sh) checks the eleven pairs in both orders.
Each passes the old one-turn test and fails the new two-turn test.
All 296 replacement candidates pass the new test.

For the full replay, first run the [full minimum search](minimum.md#reproduce-the-results).
Then run these commands from the repository root.

```sh
old=.lake/minimum/full
bash checks/delay.sh python3 "$old/omit0.out" "$old/omit0.pool"
bash checks/delay_minimum.sh python3 .lake/nets/full/remaining.tsv "$old/omit0.pool"
bash checks/advance.sh python3 .lake/delay/remaining.tsv
.lake/delay/search .lake/advance/full0/remaining.tsv 2
```

The [second script](delay_minimum.sh) checks the minimum and compares
the opening moves. The [third](advance.sh) checks every untouched
row and the 357 new requests. The last command reports zero threats.

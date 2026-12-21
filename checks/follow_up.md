# Can one queen move cover all three escapes?

**It forces mate after 66 of the 90 legal replies.** For the other
24 replies we need 23 distinct defenses. The [Lean theorem](TwoMoves.lean)
says that one player per color can make both prescribed moves on all
three lines and guarantee at least a draw **if and only if** those
23 defenses exist. For each request, a defense in either move order
suffices. A different move at either turn could have a different value.

This is a tradeoff for the opening proof. Replacing three requests
with 23 would increase the number still open from 937,175 to
937,195. We keep the smaller list and study the new positions separately.

## The second move

Start with the [three checking moves and king escapes](chains.md#three-pairs-now-have-just-one-escape).
In the direct game Black plays `5...d5+` and White escapes with `6.Kg3`.
In the other game White plays `6.d4+` and Black escapes with `6...Kg6`.
The only alternative to each escape allows immediate mate. Here is
the same queen move in each pair after the king escapes.

| Earlier pawn move | Black to play 6...Qf6 | White to play 7.Qf3 |
| --- | --- | --- |
| 3.d4 or 3...d5 | ![Queen move with the d-pawn captured](../docs/boards/follow-taken.svg) | ![Reflected queen move with the d-pawn captured](../docs/boards/follow-taken-split.svg) |
| 3.d3 or 3...d6 | ![Queen move with the white pawn on d3](../docs/boards/follow-short.svg) | ![Queen move with the black pawn on d6](../docs/boards/follow-short-split.svg) |
| 3.h4 or 3...h5 | ![Queen move with the white pawn on h4](../docs/boards/follow-wing.svg) | ![Queen move with the black pawn on h5](../docs/boards/follow-wing-split.svg) |

All six boards are first visits at clock one. Only Black can castle
in the left column and only White in the right. There is no en passant
target. The queen moves without check, leaving a fresh position at
clock two in each game.

| Earlier pawn | Legal replies | Proved mates | Shared with a previous row | Remaining |
| --- | ---: | ---: | ---: | ---: |
| Long d-pawn push | 34 | 25 | 0 | 9 |
| Short d-pawn push | 28 | 20 | 0 | 8 |
| Long h-pawn push | 28 | 21 | 1 | 6 |
| Total | 90 | 66 | 1 | 23 |

## Eight mating scripts

The [data](follow_up.txt) associate each winning branch with a script
and a deadline. Each `after` line specifies the earlier pawn move,
the reply to the queen move and the number of turns the script may
take. Each instruction gives the opponent's moves since entering
the script, followed by the move to play. A single word gives the
first move. The largest group uses the same program on 29 boards.
The choice of program can depend on the starting board. Once it
starts, only the opponent's moves select the continuation.

| Plies to mate at most, starting after the reply | Pairs assigned that deadline |
| ---: | ---: |
| 1 | 24 |
| 3 | 8 |
| 5 | 30 |
| 9 | 3 |
| 11 | 1 |

The [generator](follow_up.py) checks all 218 paths in both games
with python-chess and emits a Lean proof. The kernel checks each
[script](../SolveChess/Reflect/Script.lean) against both actual
histories, including draw claims. These are upper bounds on time
to mate. No shortest-mate claim is needed.

## Two histories, one remaining request

| Which pawn moved last | Black to move | White to move |
| --- | --- | --- |
| h-pawn, 7.h4 or 7...h5 | ![White played h4 last, target h3](../docs/boards/follow-short-same.svg) | ![Black played h5 last, target h6](../docs/boards/follow-short-same-split.svg) |
| d-pawn, 7.d3 or 7...d6 | ![White played d3 last, no target](../docs/boards/follow-wing-same.svg) | ![Black played d6 last, no target](../docs/boards/follow-wing-same-split.svg) |

Both pawn orders give clock zero and a first visit. Castling rights
are unchanged. The raw targets h3 and h6 in the first row allow no
legal en passant capture. The position keys therefore agree down
each column. [AdvanceBook](../SolveChess/Reflect/AdvanceBook.lean)
checks the matching keys, clocks and fresh histories before reusing
a defense. Of the 23 retained requests, nine have clock zero and
14 have clock three.

## What the 23 defenses would have to do

[FollowUp](../SolveChess/Reflect/FollowUp.lean) combines the earlier
check, the queen move and the attack-by-attack conditions. A strategy
that commits to both moves must still defend the escape after the
first move. Conversely, at a defensible state a player may choose any
move that leaves a defense. The theorem `prefer` proves that making
such a choice anew on every turn preserves the guarantee. Here the
move prescriptions agree across the three walks, so one player for
each color can satisfy all of them together.

We also tested every one of the 24 unresolved histories, including
both pawn orders. From each start the opponent can force any
non-losing strategy to play **at least two more moves without check
within 17 plies** on some line. The line can depend on the strategy.
This is a restriction on play, with no conclusion about who wins.

The [reply trees](compel.cpp) cover every allowed move with one
move without check in reserve. Once that allowance is spent, each
tree answers all further checks until none are available. A cooperative
path to mate at each leaf rules out a dead position. We checked
106,118 replies and 81,985 live leaves per opening order.

A position can occur twice inside a tree. The [Lean checker](../SolveChess/Reflect/Compel.lean)
and [independent replay](compel.py) test for a current draw claim
and a claim by announcing any legal move, including one outside
the allowance. The opening prefix still has to be fresh.

## Reproduce the checks

Run with Lean, a C++20 compiler and Python with `chess==1.11.2`.

```sh
bash checks/follow_up.sh python3
```

The [script](follow_up.sh) also verifies the reduction on a sample
containing the three original requests and the 23 proposed replacements.
It checks that removing one answer breaks both verifiers. To repeat
the full comparison, first [build the fixed list and pool](chains.md#reproduce-the-checks)
and run the following command.

```sh
bash checks/follow_up.sh python3 .lake/chains
```

Adding just the new paths to the pool produces no further returns.
With the 23 targets supplied, the replays verify 343 replies against
378 attacks and recover the three original requests. The alternative
list stays in `.lake/follow/alternative.tsv`. The fixed list is unchanged.

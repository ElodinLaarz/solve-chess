# What if several routes reach the same position?

**Changing Black's fifth reply across whole groups of routes saved
9,466 requests.** With the new opening fixed, we proved 56 wins in
both move orders. That leaves **927,653 pairs**. Each pair needs a
full-game defense at its recorded clock in at least one move order.
The [composition theorem](../SolveChess/Reflect/Rejoin.lean) would
then give a weak solution. We have no such collection of defenses yet.

| Step | Change | Pairs left |
| --- | ---: | ---: |
| [Earlier opening](chains.md) | | 937,175 |
| Old requests still used | -15,840 | 921,335 |
| New requests used by the revised opening | +6,374 | 927,709 |
| Mate against every legal reply | -56 | 927,653 |

The middle two rows describe one change to the opening. The 921,335
old requests alone do not suffice. The 15,840 avoided requests have
no new proof of their value.

## Why change several moves together?

Take `1.Na3 e5 2.e3 Bb4 3.Qf3 Nc6 4.Qd5 e4`. White can advance the
f-pawn one square or two. Black can capture it either way. The arrows
show the alternative, a queen check.

| After 5.f3 | After 5.f4 |
| --- | --- |
| ![Black can check after the single push](../docs/boards/redirect-three.svg) | ![Black can check after the double push](../docs/boards/redirect-four.svg) |

In both cases Black is to play at clock zero with all castling rights.
Only the double push makes `f3` an en passant target. After
`5...exf3` the positions agree, including the clock and rights.
The capture was en passant in the second line. Neither line has
visited this destination before.

![White has 41 moves after either capture](../docs/boards/redirect-capture.svg)

After `5...Qh4+`, White has just `Kd1`, `Ke2` and `g3` in each
line. The clock is one, castling rights are unchanged and the en
passant opportunity is gone. The f-pawn remains on different squares.

| After 5.f3 Qh4+ | After 5.f4 Qh4+ |
| --- | --- |
| ![White to play with the pawn on f3](../docs/boards/redirect-three-check.svg) | ![White to play with the pawn on f4](../docs/boards/redirect-four-check.svg) |

The [small test](redirect.py) covers all 20 first moves and supplies
requests for every deviation along these lines. Its totals show
why optimizing one move at a time can miss an improvement.

| Black's choices | Replies needed here | Requests in the test |
| --- | ---: | ---: |
| Capture both times | 41 | 402 |
| Check only after 5.f4 | 41 + 3 | 405 |
| Check both times | 3 + 3 | 367 |

The single change leaves another way into the position with 41 moves.
Changing both saves 35 requests. Deleting even one of the six new
answers makes both checkers reject the test.

## How we picked and checked the replies

We grouped incoming routes by the position after Black moved and
estimated how many requests depended exclusively on each group.
For each route we searched first among checks, then among moves
passing the material filter in [book.hpp](book.hpp). We tried to
make the total number of new requests smaller than the number
exclusive to the group. Stockfish 18 helped select candidates at
12,000 and 80,000 nodes. Scores play no role in verification.

The [2,039 proposals](redirect.txt) are complete move histories.
The [search](rejoin.cpp) may suggest the same reply when White's
castling rights differ. It tries that reply on the actual board,
checks the clock needed at every successor, and falls back to its
usual search if necessary. It preserves all old request histories
and clocks. For new keys it records the earliest clock found.

We proposed 7,378 new requests. Of these, 1,004 were unused.
The replay reports 16,844 unused rows because its input contains
both the 937,175 old rows and all the proposals. Only 15,840 of
the unused rows belonged to the old book.

The [compiled Lean replay](../Reuse.lean) checked 806,573 replies
and 5,796,140 legal attacks at 406,368 distinct positions, covering
all 20 first moves. It checked 4,190 distinct transfers requiring
en passant simulation. An [independent replay](reuse_audit.py)
with python-chess agreed on the retained rows. The new requests
pass the [short tactical tests](third.md) in both move orders.
These tests give no full-game bound.

## A single plan after six different pawn advances

The [224 shared instructions](redirect_mates.txt) guide the search
for 56 complete mating trees among the new requests. The [ranked
replay](../RankedReplay.lean) verified them in both move orders with
27,414 ranked keys. The deadlines range from 3 to 27 plies. They
bound the time to mate without asserting optimality.

[Six pairs](Redirect.lean) admit the same three-ply plan. Here are
two of them, with the direct and reflected histories side by side.
All four positions have clock zero and are new in their histories.

| Pawn advance | Black plays 6...Qh4+ | White plays 7.Qh5+ |
| --- | --- | --- |
| One square | ![Black to play after f3](../docs/boards/redirect-queen-f3.svg) | ![White to play after f6](../docs/boards/redirect-queen-f3-split.svg) |
| Two squares | ![Black to play after f4](../docs/boards/redirect-queen-f4.svg) | ![White to play after f5](../docs/boards/redirect-queen-f4-split.svg) |

The rook move cost White queenside castling in the direct line
and Black queenside castling in the reflected line. The double
pushes leave raw targets `f3` and `f6` respectively. Neither
target permits a legal capture here. The only reply to the check
is `g3` or its reflection `...g6`. The queen takes the pawn with mate.

The queen check leaves the clock running. [Script.atWindow](../SolveChess/Reflect/Script.lean)
proves that the same script and deadline work at any reachable
arrival with the same position key, clock and counts of keys since
the last reset. At clock zero, only the current key remains.
`Script.atZero` and the kernel proof of `Redirect.six` therefore
cover every reachable clock-zero arrival at all twelve keys.
This does not extend the win to arbitrary clocks. Across the 56
pairs, the opponent can claim a draw from clock 98 after 26 of
the chosen first moves.

## Reproduce the checks

Use Lean, a C++20 compiler and Python with `chess==1.11.2`. The first
command runs the small comparisons, rejection test, kernel proof
and all 56 mating trees. For the second, first produce the
[earlier full book](chains.md#reproduce-the-checks) and run
`bash checks/follow_up.sh python3` for the extra candidate paths.

```sh
bash checks/redirect.sh python3
bash checks/redirect.sh python3 .lake/chains
```

The [full run](redirect.sh) checks the opening, tests the new
requests, verifies the wins against the retained list and checks
the digest of `.lake/redirect/remaining.tsv`. The large replay uses
compiled Lean and the independent auditor. Only the general
theorems and the six-pair example use kernel proofs here.

# How many requests can this search avoid?

**2,779 of the [939,667 remaining pairs](nets.md).** Rebuilding the
opening leaves **936,888** requests for full-game defenses. This is
the minimum for the current search graph. There are two ways to
choose that many requests. The two plans play identical moves and
differ in just one request.

This is a change of opening replies. We proved no new game values
by omitting requests. For each request we still need a strategy
guaranteeing at least a draw for Black in the direct order or for
White in the reflected order. [The reduction](../SolveChess/Reflect/Rejoin.lean)
lets us choose the order separately for every pair. Whether all
936,888 requests have such a strategy is open.

## Why are there two choices?

The opening reaches the top left position by
`1.a4 e5 2.e3 Bb4 3.Qg4 Nc6 4.Kd1 e4 5.Ke1 Nb8 6.h3`.
White's king came back to e1 and lost both castling rights.
On the right, the reflected king went to d8 and back. The four
positions in each column have identical piece placement. In the middle
two rows a rook made the round trip. In the last row it was a knight.

| Opponent's castling rights | Direct, Black to move | Reflected, White to move |
| --- | --- | --- |
| Neither, the actual exit | ![White king returned to e1.](../docs/boards/minimum-common.svg) | ![Black king returned to e8.](../docs/boards/minimum-common-split.svg) |
| Queenside only | ![White h-rook returned to h1.](../docs/boards/minimum-queen.svg) | ![Black h-rook returned to h8.](../docs/boards/minimum-queen-split.svg) |
| Kingside only | ![White a-rook returned to a1.](../docs/boards/minimum-king.svg) | ![Black a-rook returned to a8.](../docs/boards/minimum-king-split.svg) |
| Both, one ply later | ![White knight returned to b1.](../docs/boards/minimum-later.svg) | ![Black knight returned to b8.](../docs/boards/minimum-later-split.svg) |

The first three rows have clock zero. The last has clock one.
No position key repeats along any of the eight histories.
The defender retains both castling rights. Only the queenside row ends with a double pawn move. Its en passant targets are
a3 and a6, respectively. Neither side has a legal en passant capture,
so the targets disappear from the repetition keys.

The [kernel proof](Minimum.lean) establishes three facts.

* `reachable` proves all eight histories can be played. A cooperative
  path to mate rules out an earlier automatic ending in a dead
  position. The players need not follow that path.
* `late` checks why both full lists can retain the last row and
  still need one of the rook rows. A defense against both castling
  rights at clock one would transfer to the exit at clock one.
  The actual exit follows a pawn move. That resets the clock to
  zero, so the direct lookup fails.
* `sufficient` takes **one** non-losing strategy from **any one** of
  the four rook histories. It supplies non-losing strategies at
  **both** king positions, for every clock and history. A defense
  against an opponent with an extra castling right still works when
  the opponent has lost that right.

The two alternatives give the opponent different options. This proof
does not transfer a defense from one rook history to the other.

## Where does the minimum come from?

The [search](rejoin.cpp) fixes the reply `1...e5` to each of the 20
first moves. It also fixes a pool of 283,089 White turns from the
request and candidate paths. With every request
available, 174,468 turns can be covered. The search must cover every
legal attack at a chosen White turn. After an attack Black may use a
retained request, give mate, or play back into the pool. Matching
allows extra castling rights for the attacker and, at a Black turn,
ignoring an available en passant capture. Replay checks that the
resulting transfers work at the actual positions.

The search computes the earliest usable clock at each White turn.
It starts at zero and raises requirements until they stop changing.
A quiet move pays one ply. A pawn move or capture requires an answer
at zero. Using a request directly costs no move. The cheapest reply
must work against each attack, so the largest of those requirements
determines the clock at the White turn. This also handles cycles.

| Test | Result |
| --- | ---: |
| Removing a request by itself breaks coverage of a first move | 936,876 |
| Removing a request by itself preserves all 20 first moves | 2,791 |
| Disjoint pairs among the latter where removing both breaks coverage | 12 |
| Minimum requests needed | **936,876 + 12 = 936,888** |

Deleting more requests can only raise requirements. That makes the
individual failures permanent. Each of the 12 disjoint pairs costs
at least one further request, even with all other requests available.
The search constructs a book that meets this lower bound. Any equally
small list must choose one member of every pair and cannot include
any other optional request. Testing the choices, pruning a branch
as soon as it loses a first move, leaves just two lists.

This lower bound comes from a C++ calculation for this pool, move
selection rule and clock model. New positions, different transfers
or a new independent defense can change it. The Lean kernel checks
the castling example and the general reduction. The large replays
check that the plans suffice given their requests. They do not
establish the lower bound.

## Reproduce the results

Run `bash checks/minimum.sh python3` with `chess==1.11.2`. The short
CI test uses a 414-request book with the same castling choice.
It rebuilds the book from scratch for every single deletion, then
tries each of the seven individually dispensable requests as the
only survivor among those seven. Exactly two choices work. Both replays check
28 replies against 593 attacks and leave 408 requests.

For the full search, first run the [longer win checks](nets.md#reproduce-the-checks)
with the optional path pool. From the repository root run

```sh
bash checks/minimum.sh python3 .lake/nets/full/remaining.tsv .lake/nets/combined.txt
```

The [script](minimum.sh) records zero-based request indices in
`.lake/minimum/full/certificate.txt`. The [Python check](minimum.py)
validates the pair and omission lists, checks the one swap and
reconstructs the two expected sets. For each plan, [compiled Lean](../Reuse.lean)
and [python-chess](reuse_audit.py) replay 708,601 replies against
5,728,637 attacks from 310,383 distinct White turns. This
number exceeds the pool size because several actual positions with
different castling rights can share the same pool entry.
[FreshPairs](../FreshPairs.lean) checks both histories, their clocks,
the absence of repeated keys and a way to prevent promotion on the
next turn. Removing both rook alternatives leaves an uncovered attack.

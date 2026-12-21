# Can we check one book from the first move?

**Yes, conditionally on 940,081 pairs of positions.** For each pair,
it would suffice to prove one player can avoid losing for the rest
of the game. We can choose Black in the first history or White in
the second, independently for each pair. We do not know if all the
pairs are defensible.

| Experiment | Requests before | What changed | Requests after |
| --- | ---: | --- | ---: |
| Keep the [previous opening](allowance.md) | 958,857 | 17,536 starts can return to other requests | 941,321 |
| Choose replies again from the opening | 941,321 | 1,240 requests avoided | **940,081** |

The first experiment supplies a conditional defense for every removed
start. In the second, some starts simply drop out of the book. Their
values remain unknown. Neither count measures how close we are to
solving chess.

## A bishop sacrifice with three continuations

| Black to move, clock one | White to move, clock one |
| --- | --- |
| ![Black can take on f2.](../docs/boards/rejoin-start.svg) | ![White can take on f7.](../docs/boards/rejoin-start-split.svg) |

On the left, play 1.c3 e5 2.g4 Nc6 3.c4 Bb4 4.c5 Nb8 5.Qb3 Bxc5
6.Qd1. On the right, play 1.e3 c6 2.e4 g5 3.Nc3 c5 4.Bb5 c4
5.Nb1 Qb6 6.Bxc4 Qd8. Both positions are first occurrences with
castling rights `KQkq`. None of the boards on this page has an en
passant target.

The bishop check forces the king to capture. The queen then gives
check, and the king has exactly three legal moves.

| After 6...Bxf2+ 7.Kxf2 Qh4+, White to move | After 7.Bxf7+ Kxf7 8.Qh5+, Black to move |
| --- | --- |
| ![The white king can go to e3, f3 or g2.](../docs/boards/rejoin-check.svg) | ![The black king can go to e6, f6 or g7.](../docs/boards/rejoin-check-split.svg) |

The clock is one again. These are first occurrences. Only Black
retains castling rights on the left (`kq`), only White on the right
(`KQ`). Those rights persist through the rest of the example.

* **Two escapes reach earlier requests.** On the left, 8.Ke3 or
  8.Kf3 gives the same key and clock as 1.c4 e5 2.c5 Bxc5 3.g4
  Bxf2+ 4.Kxf2 Qh4+ followed by the same king move on move five.
  On the right, 8...Ke6 or 8...Kf6 matches 1.e3 c5 2.e4 c4
  3.Bxc4 g5 4.Bxf7+ Kxf7 5.Qh5+ followed by the same king move.
  Each earlier history saves six plies. All four arrivals have clock
  two and no repeated key. Both requests still need a defense.
* **The third escape permits a perpetual.** The queen captures
  the g-pawn with check, resetting the clock to zero.

| After 8.Kg2 Qxg4+, White to move | After 8...Kg7 9.Qxg5+, Black to move |
| --- | --- |
| ![First occurrence at clock zero. White can play Kf2.](../docs/boards/rejoin-capture.svg) | ![First occurrence at clock zero. Black can play Kf7.](../docs/boards/rejoin-capture-split.svg) |

The king can step back toward the f-file. That square was occupied
before the capture, but the missing pawn changes the position. The
arrow now leads to a first occurrence in each game.

| After 9.Kf2 Qh4+ 10.Kg2 Qg4+, White to move | After 9...Kf7 10.Qh5+ Kg7 11.Qg5+, Black to move |
| --- | --- |
| ![Second occurrence at clock four.](../docs/boards/rejoin-repeat.svg) | ![Second occurrence at clock four.](../docs/boards/rejoin-repeat-split.svg) |

The placement in each column is unchanged from the previous diagram.
The clock is **four** and each position has occurred twice. Each
arrow's destination has occurred once since the capture.

What if the king changes course? On the left, after 9.Kf2 Qh4+,
10.Ke3 Qd4+ 11.Kf3 Qf4+ 12.Kg2 Qg4+ also returns. So does 10.Kf3
Qf4+ 11.Kg2 Qg4+. The reflected moves work on the right.
[Lean's kernel](Rejoin.lean) verifies all the moves from four
positions in check. Once the pawn is gone the defender can avoid
losing at any clock and history, even if a draw ends play early.
The two escapes **before** the capture explain why this does
not settle the original request.

## How the search works

The [search](rejoin.cpp) collects positions after defensive replies
from earlier paths. It tries to use them at the earliest clock that
can work. A non-resetting move can reach a defense requiring clock
five from clock four. A pawn move or capture can use only a defense
available at zero. A defender needs one reply. An attacker can pick
any legal move, so the search takes the largest clock requirement
over those moves. The requirements start at zero and increase until
they stop changing. A cycle survives only if all escapes are covered.

For the fixed opening, 452 of the 17,536 first replies give check.
The other 17,084 show why looking only for checks misses many returns.
Those moves lead to 11,946 distinct keys, with 2,229 reached at more
than one clock. The search removed 15 of the 673 [shared targets](converge.md).
It retained 935,146 requests as possible providers and passed through
6,175 others unchanged.

For the second experiment we added the moves inside the earlier
[checking circuits](circuit.py) to the search pool. Starting at
each of the 20 first moves, we try a local continuation before
asking for an outside defense. The replay needs only the plan and
the candidate list. It makes no assumption about the value of an
earlier circuit or the correctness of an earlier search.

| Replay | Distinct positions where the opponent moves | Recorded replies | Legal attacks checked |
| --- | ---: | ---: | ---: |
| Fixed opening | 276,754 | 678,853 | 5,597,406 |
| From all first moves | 284,276 | 683,817 | 5,712,916 |

## What the checks establish

[Compiled Lean](../Reuse.lean) plays each move, expands every attack
at the earliest recorded clock and checks the whole graph with
[Responses.check](../SolveChess/Reflect/Responses.lean). An external
answer must be retained. [Reuse.hit](../SolveChess/Reflect/Reuse.lean)
allows extra castling rights for the attacker. When ignoring an en
passant option for the defender it also checks that every possible
answer still works with the actual rights and clock.
[python-chess](reuse_audit.py) independently replays the moves
and compares the entire output list.

A defense valid at every history may work on a repeated key. Indeed,
204 of the 17,536 removed starts repeat their endpoint in at least
one move order. A strategy proved only at a particular history
requires more care. [The history audit](../FreshPairs.lean) checks
that **no key repeats anywhere in either history** of each of the
940,081 final requests. It checks legal prefixes, equal clocks and
matching reflected keys. Reachability also depends on whether the
game could already have ended in a dead position.

[Reuse.fromPairs](../SolveChess/Reflect/Rejoin.lean) proves the
conditional result in the kernel. If the tests pass and each pair
has a defense in either order, both players can avoid losing from
the opening. A hypothetical winning attack at a request would
itself rule out an earlier dead position on its two paths. The
large numerical replays run as compiled programs. The kernel checks
the general implication and the small bishop example separately.

## Which shared defense should we try first?

We kept the candidate moves fixed and withheld the 656 shared
targets still on the list, one at a time. One target had the
largest effect. Without it, only **seven of the 20 first moves**
still had a route through this pool of moves.

| Black to move, clock two | White to move, clock two |
| --- | --- |
| ![Black has four queen checks.](../docs/boards/rejoin-target.svg) | ![White has four queen checks.](../docs/boards/rejoin-target-split.svg) |

The left line is 1.a3 e5 2.c3 Nc6 3.e4 Qh4 4.g4 Qd8 5.a4 Nb8
6.f4 Qh4+ 7.Ke2. The right line is 1.e3 a6 2.e4 c6 3.Nc3 e5
4.Qh5 g5 5.Qd1 a5 6.Nb1 f5 7.Qh5+ Ke7. The queen returned to the
same square, but the pawn moves changed the board. Both positions
are first occurrences with no en passant target. Castling rights
are `kq` on the left and `KQ` on the right.

**Any winning strategy needs a non-check on some line.** The
[kernel proof](Rejoin.lean) gives seven replies that exhaust every
sequence of checks. Three initial checks lose the queen at once.
After the fourth, a knight block leaves two more checks, both
answered by capturing the queen.

| Black gives check on the left | White gives check on the right |
| --- | --- |
| 7...Qxh2+ 8.Rxh2 | 8.Qxh7+ Rxh7 |
| 7...Qe1+ 8.Qxe1 | 8.Qe8+ Qxe8 |
| 7...Qf2+ 8.Kxf2 Bc5+ 9.Ke2 | 8.Qf7+ Kxf7 9.Bc4+ Ke7 |
| 7...Qxg4+ 8.Nf3 Qxf3+ 9.Kxf3 | 8.Qxg5+ Nf6 9.Qxf6+ Kxf6 |
| 7...Qxg4+ 8.Nf3 Qg2+ 9.Bxg2 | 8.Qxg5+ Nf6 9.Qg7+ Bxg7 |

Each final position leaves the attacker without a check. This
rules out a checks-only win at any deadline. The game value and
the required non-losing strategy remain open.

The search could also cover all 20 first moves with 16 of the 656 targets
withheld together. Removing all 656 left no first move covered.
These tests only measure dependence on a selected pool of replies.
The [next experiment](compel.md) expands that pool and checks a
new book. It also shows why a checks-only strategy cannot even
guarantee a draw at this pair.

## Reproduce

With C++20, the repository's Lean toolchain and a Python interpreter
with `chess==1.11.2`, run `bash checks/rejoin.sh python`. This checks
the example and a small book covering all first moves. It also
rejects a forward reference, a missing king escape, a late defense,
an omitted first move and a repeated history.

After the earlier stages of the manual [workflow](../.github/workflows/lean.yml)
have populated `.lake`, run `bash checks/rejoin.sh python .lake` for
both full experiments. To verify just the new book, unpack the
`rejoined-requests` artifact into a directory named `book` and run
the following from the repository root.

```sh
lake build reuse freshPairs --wfail
.lake/build/bin/reuse --opening book/remaining.tsv book/one.plan book/replayed.tsv
python checks/reuse_audit.py --opening book/remaining.tsv book/one.plan book/replayed.tsv
.lake/build/bin/freshPairs book/replayed.tsv
cmp book/one.tsv book/replayed.tsv
```

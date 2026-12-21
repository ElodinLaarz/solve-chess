# Longer mates and returns to other requests

The [previous search](threats.md) left 966,771 requests for a
full-game defense. This search keeps the opening moves fixed.

| What the replay checks | Removed | Remaining |
| --- | ---: | ---: |
| Independent wins in both opening orders | 12 | 966,759 |
| Returns that depend on the remaining defenses | 7,076 | **959,683** |

The first row gives playable strategies now. The second means that a
defense for the remaining requests would also cover the removed ones.
The opening proof is still conditional.

## A win within 21 plies

| Black to play after 6.Be2 | White to play after 6...Be7 |
| --- | --- |
| ![Black can check the king on d3 by pushing the e-pawn.](../docs/boards/long-check.svg) | ![White can check the king on d6 by pushing the e-pawn.](../docs/boards/long-check-split.svg) |

The direct line is 1.e3 e5 2.Qg4 Nc6 3.Ke2 Qf6 4.Qb4 Bxb4
5.Kd3 Qd8 6.Be2. The reflected line is 1.e3 e6 2.e4 Qg5 3.Nc3 Ke7
4.Qf3 Qb5 5.Bxb5 Kd6 6.Qd1 Be7. Each board has occurred once at
clock three, with no en passant target. Castling rights are `kq`
on the left and `KQ` on the right.

**6...e4+** on the left and **7.e5+** on the right reset the clock.
One of the 43 paths on the left runs 7.Kc4 d5+ 8.Kb3 Na5+ 9.Ka4 Bd7+
10.Bb5 Bxb5+ 11.Kxb5 a6+ 12.Kxb4 c5+ 13.Kxc5 Rc8+ 14.Kb4 Rc4+
15.Ka3 Qd6+ 16.b4 Qxb4#. The proof covers every escape in both
openings, including the first checking move in the deadline.

### Why shorten each branch?

A checkmate at every leaf alone can miss a draw claim. With the
first continuations found for the direct opening above, White could
announce a move that would produce a third occurrence before mate.
The [search](threats.cpp) now tries increasing deadlines **at every
defender turn**. Among moves at the first successful deadline it
prefers the one with the fewest replies. The independent replay
checks both histories for premature draws.

The 12 wins use 1,404 distinct keys in the direct orientation. Their
mate deadlines are 13 plies for two pairs, 15 for one, 17 for one,
19 for three and 21 for five. These are upper bounds. The search
requires every defending move to give check and stops after eleven
such moves. The [kernel tests](Threats.lean) assemble one player per
color for the wins and a separate pair that can avoid losing at any
clock and history on the covered boards.

## When one return depends on another

The [second search](bridges.cpp) tries a reply and checks every legal
opposing move. If an attack leaves the list, it can play another
reply and check all the new attacks. It allows a non-check on the
first, second or third defensive move in separate searches, then
tries two moves without requiring either to give check.

A proposed destination can itself be a candidate for removal. At the
same key we can use the other candidate's reply if the clock is late
enough. When rights differ, the search replays the proposed moves
on the actual board. It expands these continuations in order of path
length and rechecks a transposition reached at an earlier clock.
Only retained requests can serve as external providers.

* A `reply` line names the source row and first defensive move.
  Each following `via` starts just after that move and supplies
  attack and defense pairs. A `keep` line identifies a retained
  provider. All other input rows pass through unchanged.
* [Lean](../Reuse.lean) validates each listed opening in both orders
  and plays the moves. It checks the local positions together with
  [Responses.check](../SolveChess/Reflect/Responses.lean). Every
  attack must stay inside the defense or have a verified transfer
  to a retained request. A cycle with an unanswered escape fails.
  [Reuse.reduce](../SolveChess/Reflect/Reuse.lean) proves the
  implication from retained answers to the removed requests.
* [Python](reuse_audit.py) independently replays the moves with
  python-chess and compares the entire output with the expected
  subsequence. The 7,076 removed rows refer to 511,680 retained
  providers. The replay visits 5,106,070 attacks including repeated
  visits to shared prefixes. The totals come from running the
  checkers. Only the separate 12 wins have individual kernel proofs
  in this stage.

## Reproduce

The small run uses the [12 winning starts](long_roots.tsv) and
[four conditional returns with 19 providers](bridge_roots.tsv). It
also rejects three damaged plans. The second run checks all 24
proof modules. The full search takes the output from the
[previous stage](threats.md#reproduce) and compares the generated
modules and the digests of both remaining lists.

```sh
uv run --with chess==1.11.2 bash checks/bridges.sh python
KERNEL_JOBS=2 uv run --with chess==1.11.2 bash checks/bridges.sh python
JOBS=4 uv run --with chess==1.11.2 bash checks/bridges.sh python .lake/threats/full/remaining.tsv
```

The manual workflow publishes `.lake/bridges/full/remaining.tsv`
as `bridge-requests`.

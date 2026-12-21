# Four defenses that can reuse a position

The fixed [opening book](../ROADMAP.md#can-fifth-replies-share-a-continuation)
left 156,810 requests. We kept every opening reply and proved four
continuations. **156,806 requests remain.** For each of the four, Lean gives
Black a non-losing strategy in the direct opening and White one in the
other move order. Either strategy works at every clock and history on its
respective board. These are one-sided guarantees. The value of the initial
position remains open.

## One defense in both move orders

| Black to move after 1.c3 e5 2.Qa4 Nc6 3.d3 Bc5 4.Bg5 Qxg5 5.c4 | White to move after 1.e3 c6 2.e4 Qa5 3.Nc3 d6 4.Bc4 Bg4 5.Qxg4 c5 |
| --- | --- |
| ![Black can check from c1.](../docs/boards/loop-direct.svg) | ![White can check from c8.](../docs/boards/loop-split.svg) |

Both are first occurrences at clock zero with all castling rights and no
en passant target. The reflected line takes one extra ply. Lean checks
both histories from the start, including a legal continuation to mate to
exclude an earlier dead position. That continuation requires cooperation.

In the direct opening, 5...Qc1+ 6.Qd1 Bb4+ gives White a choice.
7.Nd2 allows 7...Bxd2#. After 7.Nc3 Bxc3+ 8.bxc3 Qxc3+ 9.Qd2 Qxa1+,
10.Qc1 allows 10...Qxc1#. White can instead return to a previous position.

| After 9...Qxa1+, first visit, clock 0 | After 10.Qd1 Qc3+ 11.Qd2 Qa1+, second visit, clock 4 |
| --- | --- |
| ![White to move in check for the first time on this board.](../docs/boards/loop-first.svg) | ![White to move in check on the same board for the second time.](../docs/boards/loop-again.svg) |

Only White's queenside castling right is gone. Neither board has an en
passant target. In the right diagram Qd1 would reach its destination for
the second time, so White cannot claim a draw with it yet. The strategy
can already reuse its reply. If play continues without a claim, a fifth
visit ends the game automatically. [The executable test](Loop.lean) follows
both players through this line in their respective openings to the fifth
visit at clock 16.

## What the proof checks

[Each part](../SolveChess/ReplayParts.lean) stores its positions and a
separate list of requests. Each request names a position key and the
earliest clock at which the strategy must work. The four graphs each use
two parts, one for each side to move.

1. `Part.check` validates the local positions using the legal moves in Lean.
   At an attacking turn every move must be covered. At a defending turn
   one legal answer suffices. A part can depend on its listed requests.
2. `Part.links` checks that every request is supplied at a sufficient clock.
   The lowest clock at a key belongs to a part whose local condition has
   already passed. Using the lowest clock at every successor preserves
   that condition. [The assembly proof](../SolveChess/ReplayParts.lean)
   therefore permits two parts to depend on each other.
3. `Part.closed` gives a single full-game bound. The ordinary termination
   and draw rules justify play even if the position graph contains cycles.
   [The opening proof](../SolveChess/Reflect/ReplayParts.lean) checks the
   actual clocks, keys, histories and reachability in both move orders.

[Loop.defended](Loop.lean) applies the proof to all four pairs.
[Loop.reduce](LoopFilter.lean) shows how to combine the proved bound with
a defense of the remaining table. The command removes only exact matches
for the four histories and clocks, checks the removed rows against the
bound, and copies all remaining rows unchanged.

## Reproduce the result

Run from the root with Lean, a C++20 compiler and a Python environment
containing `chess==1.11.2`.

```sh
uv run --with chess==1.11.2 bash checks/loops.sh python
# After checks/family.sh, repeat the discovery over the whole list.
uv run --with chess==1.11.2 bash checks/loops.sh python .lake/fold-final.tsv
```

The short run uses [four starting lines](loop_roots.tsv). The full run
tries all 110,470 Black turns and leaves the 46,340 White turns alone.
[The search](loop_search.cpp) tries checks for up to ten defensive turns
with a budget of 40,000 visits per depth. It found the same four
candidates. At 423 other starts it hit the budget. Failure to find a
continuation gives no evidence that the opponent can win.

| [Starting line](LoopData.lean) | Actual clock in both openings | Search depth in defensive turns | Black turns | White turns |
| --- | ---: | ---: | ---: | ---: |
| 0 | 2 | 7 | 8 | 7 |
| 1 | 0 | 9 | 24 | 19 |
| 2 | 1 | 10 | 197 | 172 |
| 3 | 0 | 7 | 9 | 8 |
| Total in the direct orientation | | | 238 | 206 |

[The exporter](loop_batch.py) rebuilds the graphs with python-chess.
The Lean kernel independently checks the 444 positions, the links,
and the eight starting histories. The search depth limits discovery.
The resulting strategies have no turn limit. The full run writes
`.lake/loops/remaining.tsv` and compares every retained line and the
sorted checksum. The full opening list is a computational replay.
The kernel proof covers the four continuations and the general reduction.

[The separate Python search](loop_export.py) can also try non-checks.
For example, this repeats the last case without using an engine.

```sh
uv run checks/loop_export.py --turns 7 --quiet 0 c2c3 e7e5 d1a4 b8c6 d2d3 f8c5 c1g5 d8g5 c3c4 > .lake/again.lean
lake env lean -DwarningAsError=true .lake/again.lean
```

The optional `--stockfish PATH` only changes move ordering. In a trial
with 400 engine nodes per suggestion, case 3 took 17 search visits
instead of 612. Case 1 remained open after 2,500 visits with that
ordering. These counts exclude work inside the engine. Lean checks each
proposed defense independently.

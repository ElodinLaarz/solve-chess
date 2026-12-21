# What changes after the sixth attack?

**The initial value is still unknown.** The kernel proves that two
pairs of opening positions each have a move that preserves the exact
game value. The other choices lose by force. The move that preserves
the value could itself lose if the starting position is lost.

## Two exact choices

In each pair the right-hand opening starts with e3 and completes the
pawn advance on White's second turn. Every position shown is a first
occurrence with no en passant target. Only Black retains castling rights
on the left and only White on the right. Each arrow shows a legal move
before it is played.

| White to move after 1.f4 e5 2.Kf2 Qh4+ 3.g3 Bc5+ 4.Kf3 e4+ 5.Kxe4 Qe7+ | Black to move after 1.e3 f5 2.e4 Kf7 3.Qh5+ g6 4.Bc4+ Kf6 5.e5+ Kxe5 6.Qe2+ |
| --- | --- |
| ![White can return the king to f3 at clock one.](../docs/boards/sixth-run.svg) | ![Black can return the king to f6 at clock one.](../docs/boards/sixth-run-split.svg) |

**6.Kf3 and 6...Kf6 preserve the value.** The kings visited those squares
earlier, but the capture of the e-pawn has changed the board. Both moves
lead to a first occurrence at clock two. In the direct line 6.Kf5 allows
6...Nh6#. Black can also force mate after 6.Kd3 or 6.Kd5.

| White to move after 1.Nf3 e5 2.Nh4 Bb4 3.e3 Qxh4 4.Bd3 Bxd2+ 5.Ke2 Qg4+ | Black to move after 1.e3 Nf6 2.e4 Nh5 3.Bb5 e6 4.Qxh5 Bd6 5.Bxd7+ Ke7 6.Qg5+ |
| --- | --- |
| ![White can capture the bishop on d2 at clock two.](../docs/boards/sixth-take.svg) | ![Black can capture the bishop on d7 at clock two.](../docs/boards/sixth-take-split.svg) |

**6.Kxd2 and 6...Kxd7 preserve the value.** The capture resets each clock
to zero. In the direct line 6.f3 allows 6...Qxg2# and 6.Kf1 allows
6...Qxd1#. The [paired proof](../SolveChess/Reflect/SixthData.lean)
establishes reachability, a winning strategy against each discarded
move, and equality of the values before and after the retained move.

## Why the pawn moves first

| After 6.Kd5, Black to move | After 6...Kd4, White to move |
| --- | --- |
| ![Black can play b5 to cover c4.](../docs/boards/sixth-quiet.svg) | ![White can play b4 to cover c5.](../docs/boards/sixth-quiet-split.svg) |

In the first pair above, 6.Kd5 puts the king on a square that the
knight could attack from f6. Playing 6...Nf6+ immediately allows 7.Kc4.
**6...b5** covers c4 first. All 21 replies then allow **7...Nf6#**.
In the reflected opening the same idea is **7.b4** followed by **8.Nf3#**.
The two diagrams have clock two. After the pawn moves the clocks are
zero and the raw en passant targets are b6 and b3, respectively.
Neither target permits a legal capture.

[Lean checks](../SolveChess/Reflect/QuietSixth.lean) the same mating
move against every reply. Against the other 36 first moves, including
seven checks, **two king moves suffice** to avoid mate on the next move.
On the left Kc4 works against 33 alternatives and Kc5 against six.
Three allow either response. On the right the two replies are Kc5
and Kc4, with the [same counts](Sixth.lean). Other first moves
might still win with a longer continuation.

## How many positions need a defense?

The [mixed list](loops.md) asks for 110,466 Black turns and 46,340
White turns in the direct opening. We kept the earlier replies fixed.
Each White turn requires an answer to every legal attack. Expanding
them gives 1,301,268 moves. Combining these with the Black turns and
keeping the earliest clock at each key gives **985,227 distinct requests**.
Ten keys occur at both depths.

| Counterattacker turns allowed | Distinct wins found |
| ---: | ---: |
| 1 | 3,794 |
| 2 | 921 |
| 3 | 128 |
| 4 | 66 |
| 5 | 40 |
| 6 | 12 |

The [search](sixth.cpp) tests all legal moves through three turns,
allows one non-check per line at four, and tries checks at five and
six. The deadlines need not be minimal. The [compiled Lean check](../Sixth.lean)
accepts a shared table of **15,655 ranked positions**. A winning move
increases the rank, every legal escape increases it, and the only
terminal success is checkmate. [The soundness proof](../SolveChess/Reflect/Sixth.lean)
produces a player for each opening. It uses the two histories and
clocks to establish forced mate at the 4,961 selected starts. A
non-losing defense still applies with arbitrary prior repetitions.

Those 4,961 keys account for 5,445 attacks. A further 3,029 keys,
reached by 4,143 attacks, have legal replies returning to a White turn
at a sufficient clock. A return depends on the rest of the table.
The simultaneous check still requires an answer to every escape.
This leaves **977,237 distinct Black turns**. A full-game defense
there suffices to recover the 156,806 mixed requests. The counts use
different units and do not measure a fraction of chess solved.

## Replay

With Lean, a C++20 compiler and uv, run the small example from the
repository root. After [the preceding replay](loops.md#reproduce-the-result)
the second command checks the full list.

```sh
uv run --with chess==1.11.2 bash checks/sixth.sh python
uv run --with chess==1.11.2 bash checks/sixth.sh python .lake/loops/remaining.tsv
```

The short test regenerates both choices, checks the kernel proofs and
rejects a missing escape, a false return and an incorrect clock.
The full run uses compiled Lean and [python-chess](sixth_audit.py)
to compare all remaining histories and clocks. The manual workflow
publishes `.lake/sixth/remaining.tsv` as `sixth-requests`. Each line has
a halfmove clock, a tab and a direct UCI history. The full count is
a computational result. The kernel checks the general theorems and
the two example pairs separately.

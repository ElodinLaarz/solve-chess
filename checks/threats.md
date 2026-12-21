# What can a threat prove in the opening?

**40 more requests have independent, full-game answers.** The
[previous list](reuse.md) contained 966,811 requests. Keeping the
opening replies fixed leaves **966,771**. All 40 starts are after
White's sixth move in the direct opening. Each has a corresponding
defense for White in the other move order.

| Guarantee at the two actual histories | Pairs |
| --- | ---: |
| Mate within 9 plies | 3 |
| Mate within 11 plies | 6 |
| Mate within 13 plies | 20 |
| Avoid defeat, with a possible return to a previous position | 11 |

A ply is one move by one side. The deadlines include the first move
and give upper bounds on the time to mate. The last 11 cases could
still be wins. The proofs give the defender a way to avoid losing.

## Taking a queen without giving check

| Black to play after 6.Qe1 | White to play after 6...Qe8 |
| --- | --- |
| ![Black can take the queen on e1 with the queen on h4.](../docs/boards/threat-quiet.svg) | ![White can take the queen on e8 with the queen on h5.](../docs/boards/threat-quiet-split.svg) |

On the left the opening is 1.e4 e5 2.Ke2 Nc6 3.f4 Bb4 4.Kf2 Qh4+
5.Kf3 Bc5 6.Qe1. On the right it is 1.e3 e5 2.e4 Ke7 3.Nc3 f5
4.Bb5 Kf7 5.Qh5+ Kf6 6.Bc4 Qe8. Each board has occurred once,
at clock six with no en passant target. Castling rights are `kq`
on the left and `KQ` on the right.

**6...Qxe1** resets the clock. White has 24 legal replies and Black
can force mate within 11 plies including the capture. One line goes
7.Na3 Qxf1+ 8.Kg4 Qxg2+ 9.Kh5 Qg6+ 10.Kh4 Nf6 11.Ne2 Qg4#.
In the other opening **7.Qxe8** has the same guarantee. A corresponding
line runs 7...Na6 8.Qxf8+ Kg5 9.Qxg7+ Kh4 10.Qg3+ Kh5 11.Nf3 Ne7
12.Qg5#. The proof checks all replies. This one example uses 368
paths and 1,023 distinct keys in the direct orientation.

## When a return is enough

| Black to play after 6.d4 | White to play after 6...d5 |
| --- | --- |
| ![Black can check by moving the queen from f7 to c4.](../docs/boards/threat-loop.svg) | ![White can check by moving the queen from f2 to c5.](../docs/boards/threat-loop-split.svg) |

On the left, 1.e3 e5 2.Qg4 Nc6 3.Ke2 Qf6 4.Qxg7 Bb4 5.Qxf7+ Qxf7
6.d4 leaves Black both castling rights and a raw en passant target on
d3. On the right, 1.e3 e6 2.e4 Qg5 3.Nc3 Ke7 4.Qf3 Qxg2 5.Bb5 Qxf2+
6.Qxf2 d5 leaves White both rights and a target on d6. Neither target
allows a legal en passant capture. Both starts are first occurrences
at clock zero.

* After **6...Qc4+** 7.Kf3 Qf7+ 8.Ke2 Qc4+, the checked position
  recurs for the second time. The clock went from one to five.
* After **7.Qc5+** Kf6 8.Qf2+ Ke7 9.Qc5+, the reflected position
  also occurs for the second time at clock five.

The checks clear the raw en passant targets. These returns alone do
not entitle either player to claim a draw. The certificate shows how
to continue against every legal alternative, including deviations
from the loop.

## How the checks fit together

1. The [search](threats.cpp) tries checks and moves that would force
   mate by checks if the opponent passed. The pass is only a way to
   select candidates. Different limits on the threat search uncover
   different attacks. Failure under a limit says nothing about the value.
2. [Lean](../Reuse.lean) and [python-chess](reuse_audit.py) replay
   legal moves and check that the defense covers every reply across
   7,105 distinct keys. Both opening histories must agree on the clock
   and the reflected key. A separate cooperative mate establishes that
   the opening is live. The full replay compares all retained rows with
   the input in order.
3. The [exporter](threats.py) generates a kernel proof for every
   pair and a mating tree for each of the 29 bounded wins. The
   [combined defense](../SolveChess/Reflect/Threats.lean) works at
   any clock and history on its covered boards. The stronger win
   guarantee uses the actual histories and clocks.
4. To choose the first move, [advance the score](../SolveChess/Reflect/Advance.lean)
   by one ply. The winning side needs one move to a higher score.
   The other side must have a legal move and all moves must lead to
   higher scores. Keeping the higher of the old and new scores lets
   the player switch to a shorter verified continuation. The kernel
   checks that indexing the scores gives the same answer as searching
   the list.
5. [The assembly test](Threats.lean) proves the guarantees for a
   single pair of defensive players and a single pair of mating players.
   It runs each player from every applicable start. The first moves
   must be legal and either increase the winning score or keep the
   opponent inside the verified defense.

The table counts and the change to the full request list come from
the replays. The kernel checks the chess strategies. A solution
from the initial position still requires answers to the remaining
requests or another opening proof.

## Reproduce

The first command checks all 40 graphs from the [small input](threat_roots.tsv)
and assembles a sample in the kernel. The second assembles all 69
proof modules. The third repeats discovery after the
[previous reduction](reuse.md#reproduce), compares the generated
proofs and verifies the remaining file's digest.

```sh
uv run --with chess==1.11.2 bash checks/threats.sh python
KERNEL_JOBS=2 uv run --with chess==1.11.2 bash checks/threats.sh python
JOBS=4 uv run --with chess==1.11.2 bash checks/threats.sh python .lake/reuse/remaining.tsv
```

The manual workflow publishes `.lake/threats/full/remaining.tsv` as
`threat-requests`. The proof data in `.lake/threats/sample` is
regenerated from the move histories.

# One test for every placement of the kings

**Fix every piece except the kings. Then test all 4,096 ways to place the
kings at once.** Lean proves that a set of cells passing this test is a
defense for the whole game. White's draw with two pawns on each side now
needs 122 cells where the stored proof has 50,268 positions. A search that
sees only the starting position and the rules finds them in a second.

This changes nothing we know about the opening. No development target from
the opening or the larger endings was proved.

## How does one test cover so many boards?

A cell stores a background of pieces, the side to move, an en passant
target and a set of king placements. The set is one number with a bit for
each pair of squares. Lean's kernel shifts and combines such numbers
natively, so the rules of chess become arithmetic on whole sets.

| Question | Operation on the set |
| --- | --- |
| Where can this king step? | [Eight shifts](SolveChess/Cells/Bits.lean), without the pairs that would leave the board |
| When is a king in check? | A mask for each attacker, [without the pairs](SolveChess/Cells/Board.lean) where the other king blocks the line |
| Which kings allow this piece to move? | [Remove the pairs](SolveChess/Cells/Moves.lean) that block its path or leave its own king in check |
| Does the defense hold? | Black's moves must stay in the cells. White needs [some move for each pair](SolveChess/Cells.lean), and different pairs may use different moves |

Kings are the only pieces that vary. A cell with a queen, rook or bishop
works the same way, because a king on the line is the only new blocker.

| One cell holds this board | The same background with White's king on a4 |
| --- | --- |
| ![White to move. White rook a1 and king h1 against black queen a8 and king h8. The arrow shows Rxa8.](docs/boards/cells-take.svg) | ![White to move. White rook a1 and king a4 against black queen a8 and king h8.](docs/boards/cells-blocked.svg) |

White is to move at clock zero in both, with one occurrence, no castling
rights and no en passant target. The rook takes the queen on the left and
Black is left with a king. On the right White's king is in its way. The
[tested cell](checks/Cells.lean) holds 2,718 placements that leave the file
clear, and adding the board on the right makes the test fail.

[`sound`](SolveChess/Cells/Sound.lean) connects an accepted set of cells to
the same bounds every other proof here uses. `defends` returns a strategy
to play. The [three mixed boards](STRATEGY.md#why-cells-need-relations-between-pieces)
cause no trouble, since a cell never mixes two backgrounds.

## What did it buy?

![White king e1 and pawns d2 and e2 against black king e8 and pawns d7 and e7. White to play.](docs/boards/pawn-four.svg)

White is to move at clock zero with one occurrence, no castling rights and
no en passant target. All rows prove that White never loses from here, at
any clock and after any history.

| Proof of White's side | Entries | Fresh replay | Source bytes | Peak resident | Peak private |
| --- | ---: | ---: | ---: | ---: | ---: |
| Stored positions | 50,268 | 2,171 s | 6,690,848 | 5.18 GiB | 3.89 GiB |
| Stored positions, [faster test](SolveChess/Regions/Quick.lean) | 50,268 | 1,868 s | 6,312,122 | 4.80 GiB | 3.63 GiB |
| The same positions as cells | 643 | 16 to 20 s | 899,435 | 2.23 GiB | 1.16 GiB |
| **Found from the start alone** | **122** | **6 to 7 s** | **160,566** | **1.61 GiB** | **0.76 GiB** |

Every replay used 8 workers and started from nothing but the core library.
Each cell proof ran twice, taking turns with the stored ones. The two stored
proofs ran once each here. The first also took 2,187 s in an earlier run
beside other builds. [All six runs](benchmarks/regions/results/fourpawn-replays.jsonl)
are recorded.

- **Third row against the second:** the same positions with the same
  obligations, about 100 times faster. The gain comes from testing them
  together.
- **Last row:** new replies as well, and over 250 times faster than the second. The search first finds the largest
  defense in which White never promotes and Black has not promoted, then
  drops whole backgrounds while the start stays held. The earlier search
  for this side listed 9,577,550 positions and took about 4 minutes on 24
  threads.
- **The smaller starts** need 15 and 6 cells and replay in about 4 s, where
  the stored proofs take 101 s and 61 s.
- **The faster explicit test gains little.** Listing legal moves takes about
  70% of the time for a stored position, and it still has to do that.

## What did it not buy?

| Development targets | Baseline | With cells |
| --- | ---: | ---: |
| Opening requests | 0 of 20 | 0 of 20 |
| Endings with 8 to 10 pieces | 0 of 20 | 0 of 20 |

Cells enter this test as an exit. When a line reaches a pawn ending, the
search solves it on the spot. No development target can be forced into one
within six plies. An [unscored sample](tools/regionlib.py) shows the path
works from a legal 69-ply game to an accepted proof. The held-out targets
stay unopened.

- **Kings vary and nothing else does.** Eight more men on the board mean many
  more backgrounds. We have not measured how the count grows past two pawns
  a side.
- **Every bound is zero.** A defense that depends on the 50-move rule needs
  explicit positions with other bounds.
- **No castling.** Positions with castling rights are left out.

## How was it tested?

Lean's proof covers the checker. These tests look for a checker that is
sound and says nothing useful, or a mistake in the statement itself.

- The set operations match the ordinary rules on 36,000 boards from ten
  backgrounds picked to break them. They include a capture en passant that
  opens a rank, pinned pieces, blocked double steps and promotions.
- All 384 [slider positions](benchmarks/regions/slider.tsv) agree, with
  either king then moved to every free square. None needed a fallback.
- All 21 mixed boards are rejected, alone and beside accepted cells.
- Every one of the 39,190 boards in the three proofs passes the concrete
  test.
- Removing a cell that others use, or adding a pair, breaks the proof.

```sh
lake exe cellTests benchmarks/regions
lake env lean -DwarningAsError=true checks/Cells.lean
lake build Certs.Regions.Cells.FourPawn --wfail
uv run tools/region_bench.py replay --family FourPawn --method cells --mode solve --fresh
```

## Decision

The replay passes its target and all three starts are solved from the rules
alone. **The next test is three pawns on each side**, where the explicit
search ran out of memory after listing 16 million positions.

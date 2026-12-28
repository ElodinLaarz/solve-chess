# Prove regions of positions at once

**Can one checked argument defend White on many boards, and does that get
us closer to the opening?** This page sets the current experiment. The
[protocol](benchmarks/regions/README.md) gives the inputs, limits and
commands. No result here changes what we know about the opening.

## Why change direction?

[PR 18](https://github.com/ElodinLaarz/solve-chess/pull/18) leaves 927,653
pairs of positions that each need a defense for the whole game. Most of its
last reduction came from changing replies. Chess is finite, so a search
would settle it. What we lack is a proof small enough to find and check.

The first goal is an executable White strategy with a proof of
`ForcesAtLeastDraw .white strategy initialState`. That would leave a White
win and a draw open. A draw also needs Black's defense. A proved win for
either side would settle the opening at once.

## Two independent experiments

| Experiment | Question | What would count |
| --- | --- | --- |
| **Relational cells** | Can one test cover many king placements, and find defenses without stored answers? | FourPawn's White defense replays at least twice as fast from half the source bytes, with no higher peak memory, and two starts are solved from the rules alone |
| **Harder games** | If White holds with extra options for Black, can that defense carry over to chess? | A defense White can force from an open opening request, against every reply |

Either can fail while the other goes on. The harder games have
[a first result](SIMULATION.md). **The headline number is the net
gain in proved White defenses on 100 held-out opening requests, at equal
cost.** Faster pawn proofs are reported separately.

## Why cells need relations between pieces

White holds on the first two boards. Take each piece's square from one or
the other and we get the third, where Black wins starting with `Kxd4`.

| White holds | White holds | Black wins |
| --- | --- | --- |
| ![Black to move. White king d6 and pawn e3 against king c4 and pawn d5.](docs/boards/region-safe-a.svg) | ![Black to move. White king d6 and pawn d4 against king c4 and pawn d7.](docs/boards/region-safe-b.svg) | ![Black to move. White king d6 and pawn d4 against king c4 and pawn d5. The arrow shows Kxd4.](docs/boards/region-mixed.svg) |

All three have Black to move at clock zero, with one occurrence, no castling
rights and no en passant target. A list of allowed contents for each square
that admits the first two boards must admit the third. The
[21 triples](benchmarks/regions/mixed-pawns.csv) are tests every cell
checker has to reject.

## Which representation?

| Form | Verdict |
| --- | --- |
| Exact keys | The control. Each entry is one position. |
| King-pair bitmaps | Keeps every key of FourPawn's White defense in 643 groups instead of 50,268 entries. It repacks the answers and still needs a check of every position. |
| Relational cells | **Chosen for the first test.** Exact material, with a condition on how the pieces stand to each other. |
| Shared decision diagram | The fallback if the same conditions keep recurring between cells. |

Entries alone measure little, as the second row shows. We compare fresh
replay time, source bytes and peak memory. A symmetry may merge states only
after a proof that it preserves legal moves, turn, rights and the goal.

## Rules for a result

- Only Lean's kernel earns credit. Searches, engines, Python and compiled
  Lean propose and audit. No `sorry`, new axioms or `native_decide`.
- A target counts when the kernel accepts its [exact history](SolveChess/Regions/Input.lean)
  and an [executable guarantee](SolveChess/Regions/Credit.lean) with no open
  hypothesis.
- Tune on the development cases only. Publish every held-out outcome.
- If no method proves any held-out case, the result is **no signal**. The
  experiment stops as planned. It is no evidence about the general idea,
  because PR 18 proved only 124 wins among about 937,000 pairs.

## Afterwards

Three pawns on each side come next only if cells pass both parts of their
test. A complete defense after one White first move needs an answer to all
20 replies. One Black defense that always uses the same double pawn push
would settle both sides by the [split theorem](https://github.com/ElodinLaarz/solve-chess/blob/ddaa56739fca900edb14ed2bb75a119e23e29d3f/SolveChess/Reflect/Split.lean).
Neither route has to wait for the pawn starts.

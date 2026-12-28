# Defend a harder game, then play chess

**Give Black more freedom than chess allows. If White still never loses,
White never loses in chess.** Lean now proves this transfer and applies it
to one family with any number of black bishops and pawns. White can force
play into that family from a legal game outside it. No development target
from the opening or the larger endings was proved, so this changes nothing
we know about the opening.

## What must a harder game get right?

[`Harder`](SolveChess/Simulation.lean) replaces positions by simpler states.
Its main theorem, `defends`, needs all of these.

- Every legal black move has a counterpart in the model. **All** moves the
  model allows Black keep White safe, including those chess forbids.
- When White can move in chess, the model has a reply. The reply is legal in
  chess and stays safe.
- No safe state hides a checkmate, and the turns agree.

The second point is easy to miss.

| White has one legal move |
| --- |
| ![White king a1 and pawn a3 against black king c1, queen b5 and pawn a4. The arrow shows Ka2.](docs/boards/corner-trap.svg) |

White is to move at clock zero with one occurrence, no castling rights and
no en passant target. After `Ka2` Black mates with `Qb2`. A model that forgot
`Ka2` would call this stalemate and claim a draw. `no_false_stalemate`
proves that no model with that gap can call the state safe, and
`no_forced_loss` that no model can hold any position Black wins.

## Which game did we make harder?

White has only a king, on or next to a corner. Black has a king, pawns on
that corner's file, and bishops that cannot reach the corner's color.

| One bishop and one pawn | Three bishops and two pawns |
| --- | --- |
| ![White king a1 against black king b3, bishop f1 and pawn a4. The arrow shows Kb1.](docs/boards/corner-one.svg) | ![White king a1 against black king b3, bishops c8, d7 and g8 and pawns a4 and a5. The arrow shows Kb1.](docs/boards/corner-crowd.svg) |

White is to move at clock zero in both, with one occurrence, no castling
rights and no en passant target. **Both boards are the same state.** The
[model](SolveChess/Simulation/WrongBishop.lean) keeps the kings, the turn
and whether a black piece stands on the corner. It forgets every bishop and
pawn, so Black may put them anywhere they are allowed to stand, pass, or
move the king to any square away from White's. White steps into the corner
whenever possible, takes whatever is there, and otherwise steps next to it.

The defense holds at any clock and after any history, for a1 and for h1.

We started here in place of a locked pawn front. The locked front proved in
[PR 18's stack](https://github.com/ElodinLaarz/solve-chess/blob/ddaa56739fca900edb14ed2bb75a119e23e29d3f/SolveChess/Wall/Closed.lean)
is a dead position, so the game ends there and White has nothing to do. In
the corner play goes on, and Black can still mate if White helps.

## Can White force the way in?

![White king d4 against black king h7, bishop h3 and pawn a5. The arrow shows Kc3.](docs/boards/corner-race.svg)

White is to move after [a legal game](tools/regionlib.py) of 96 plies, at
clock one. White's king is outside the family. It starts with `Kc3`, and
Lean accepts a defense with 15 stored positions that answers every black
reply until the king reaches the corner or Black is left with a king. The
baseline cannot prove this target within six plies.

The game was picked to show this. It earns no score.

## Did it help with the benchmark?

| Development targets | Baseline | With the corner |
| --- | ---: | ---: |
| Opening requests | 0 of 20 | 0 of 20 |
| Endings with 8 to 10 pieces | 0 of 20 | 0 of 20 |

We also asked whether a rule for repeated checks would find anything to do.
[Letting White play only checks](tools/region_checks.py) holds none of the
40 targets. Eight searches ran out of time and stay undecided. We did not
write that rule.

## How was it tested?

- All 189,510 placements of the kings, one bishop and one pawn that the
  model covers pass the ordinary local test, and its reply is legal and
  stays inside on each board where White can move.
- Boards with a bishop of the right color, a knight, or White's king too far
  away are left out, as they should be.
- The strategy uses no choice axiom. An earlier version did, through a bound
  that read the model with its proofs. The benchmark refused it.

```sh
lake env lean -DwarningAsError=true checks/Simulation.lean
lake exe simulationTests
uv run tools/region_bench.py evaluate --set sample --split dev --method simulation --expect 3
uv run tools/region_checks.py
```

## Decision

No development target was proved, so by the protocol **this family stops
here and gets no held-out score**. The transfer theorem stays. The next
family should come from an actual unsolved request, picked for the state
that White can force.

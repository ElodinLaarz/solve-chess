# Solve Chess

**Can either side force a win from the standard starting position, or can
both sides avoid losing?**

Our goal is a [weak solution](https://webdocs.cs.ualberta.ca/~jonathan/publications/ai_publications/ijcai05checkers.pdf#page=1).
We want to prove the outcome under perfect play and give a strategy that a
player can follow from the first move. Proving the outcome alone would be an
*ultra-weak solution*. A *strong solution* would also give optimal play from
every legal position.

## What would prove each result?

| Result | What the proof must show |
| --- | --- |
| White wins | White can force checkmate no matter how Black plays. |
| Black wins | Black can force checkmate no matter how White plays. |
| Draw | Each side has a strategy that guarantees at least a draw against every legal response. |

Suppose White can guarantee at least a draw after `1. e4` against all 20 of
Black's replies and every subsequent move. That rules out a forced win for
Black. But what if White can win with `1. d4`? To prove a draw, we also need
to show that Black can avoid losing against all 20 of White's first moves
and every continuation White can choose.

## Which rules apply?

We use the [2023 FIDE Laws of Chess](https://handbook.fide.com/chapter/E012023)
for legal moves and game endings, with White to move and no prior moves.
We exclude clocks, resignations, agreed draws, and tournament procedures.

- Checkmate wins. Stalemate and dead positions end the game in a draw.
- The player to move may claim a draw by threefold repetition or the 50-move
  rule. A claim can also rely on a declared legal move that would satisfy the rule.
- Fivefold repetition and the 75-move rule end the game automatically in a
  draw. Checkmate on the last move takes precedence.

The proof must account for castling rights, legal en passant captures,
repetition history, and the count of moves since the last pawn move or capture.

## How can someone check the solution?

The solution must include the strategies needed for the result and an
independently verifiable proof. For each strategy, a reviewer must be able to
check that every prescribed move or draw claim is legal, every legal response
is covered, and every resulting game ends with the promised result or better.

A single line of play, an engine score, or an unbeaten record leaves open
what happens when the opponent plays something else.

## Lean 4 formalization

Lean proves that chess has a definite result under perfect play.
`exists_weakSolution` and `exists_strongSolution` use classical choice and
leave the result of the opening unknown. The type `WeakSolution` also
admits noncomputable strategies.

**To solve chess**, exhibit a concrete result from `initialState` and
publish executable strategies with proofs. A win needs a `ForcesWin`
proof for the winning side. A draw needs a `ForcesAtLeastDraw` proof for
each side. For a small worked example, `Examples.foolsSolution` proves
that Black wins with `Qh4#` after `1. f3 e5 2. g4`.

### Working with positions

Use `replay` with a proof of `LegalLine initialState moves` to reconstruct
the board, halfmove clock, and repetition history from a game. The result
includes a `ReachableState` proof. A raw `GameState` can represent a test
position with an arbitrary clock or history. Any result for such a state
depends on those assumptions.

### Modules

| Module | What it covers |
| --- | --- |
| [Basic](SolveChess/Basic.lean) | Board, pieces, moves, castling rights, and initial position |
| [Rules](SolveChess/Rules.lean) | Legal moves, proofs that each occurs exactly once, checkmate, stalemate, dead positions, and repetition identity |
| [Game](SolveChess/Game.lean) | Game state, move history, automatic endings, draw claims, and certified replay |
| [Termination](SolveChess/Termination.lean) | Proof that every move in an ongoing game decreases `stateMeasure`, so every game ends |
| [Solution](SolveChess/Solution.lean) | Strategies, guarantees, the three solution types, uniqueness of the outcome, and determinacy |
| [Examples](SolveChess/Examples.lean) | A verified mate in one, move counts, castling, en passant, promotions, stalemate, dead positions, and draw rules |

Run the proofs and examples with the pinned Lean toolchain. The project
has no external Lean dependencies.

```sh
lake build --wfail
```

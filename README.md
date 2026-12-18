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

## Where do we start?

The [research plan](PLAN.md) starts with a mate in two, then tests whether a
single defensive rule can prove thousands of positions safe.

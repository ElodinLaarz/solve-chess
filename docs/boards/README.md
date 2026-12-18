# Boards for pull requests

Embed the board beside each concrete position in a PR or review comment.
For a comparison, put the boards side by side or show the common board
once and label the different clocks or histories. Explain any earlier
occurrences of a move's destination that affect the result.

## Render a position

From the repository root, run [the tool](../../tools/board.py) with
[uv](https://docs.astral.sh/uv/). It uses the same pinned chess package as
the [rules comparison](../../checks/compare.py). No Lean build is needed.

```sh
uv run tools/board.py render queen-ka7 --fen "k7/8/2K5/1Q6/8/8/8/8 b - - 98 50" --fresh --arrow Ka7
uv run tools/board.py render queen-qb7 --fen "k7/8/2K5/1Q6/8/8/8/8 b - - 98 50" --fresh --moves Ka7 --arrow "Qb7#"
```

| Black has only Ka7 | White can mate on halfmove 100 |
| --- | --- |
| ![Black to move at clock 98. King a8 can go to a7 against the white king c6 and queen b5.](queen-ka7.svg) | ![White to move at clock 99. The queen on b5 can mate on b7.](queen-qb7.svg) |

- Use a new lowercase hyphenated name. Rendering replaces the SVG of that
  name in `docs/boards/` and prints Markdown relative to the repo root.
- Omit `--fen` to start from the initial position. Otherwise give all six
  FEN fields. The renderer checks the board and the moves. It cannot
  establish that a supplied FEN is reachable.
- `--moves` plays a sequence in SAN or UCI. Gold squares mark the last move.
  `--arrow` marks one legal candidate without playing it. Quote moves
  containing shell punctuation. White is always at the bottom.
- `Clock` counts halfmoves since a pawn move or capture. `EP` is the raw
  en passant target. `Seen` counts occurrences of the current position,
  including this one. A FEN omits history, so the tool prints `?` unless
  you use `--fresh` to start the history at that FEN. From the standard
  opening the count is automatic.

## Embed a board in a PR

Commit and push the SVG with the change, then run the following command
at the same commit. Paste the printed image links into the description or
comment. The links point at the exact commit in this public repository.
Regenerate the links if you change a board or rewrite the commit.

```sh
uv run tools/board.py pr queen-ka7 queen-qb7
```

## Show why history matters

These two views follow the [six-ply shuffle](../../PLAN.md#one-board-three-histories).
Each position shown has occurred twice. Black can declare `Ka8` for a draw
because the **destination** has already occurred twice as well.

| White considers Qc7+ | Black can declare Ka8 |
| --- | --- |
| ![White to move at clock 97 with king c6 and queen h2 against king a7. Qc7+ is marked.](queen-qc7.svg) | ![Black to move at clock 98 in check from c7. The arrow points from a7 to a8.](queen-ka8.svg) |

```sh
uv run tools/board.py render queen-qc7 --fen "k7/2Q5/2K5/8/8/8/8/8 w - - 91 87" --fresh --moves Qh2 Ka7 "Qc7+" Ka8 Qh2 Ka7 --arrow "Qc7+"
uv run tools/board.py render queen-ka8 --fen "k7/2Q5/2K5/8/8/8/8/8 w - - 91 87" --fresh --moves Qh2 Ka7 "Qc7+" Ka8 Qh2 Ka7 "Qc7+" --arrow Ka8
```

The boards use [python-chess SVG rendering](https://python-chess.readthedocs.io/en/latest/svg.html)
and piece artwork by Colin M.L. Burnett (GFDL, BSD or GPL). Each SVG
contains its FEN and a text description and loads no external assets.

Run `uv run tools/test_board.py` to check the examples and the state labels.

# Pull requests

Whenever a PR description or review comment discusses a specific chess
position, embed a generated board next to the discussion. Use
[`tools/board.py`](tools/board.py) and follow the
[board guide](docs/boards/README.md). Use commit-pinned Markdown in GitHub
discussions so diagrams survive branch deletion.

Show the correct side to move, clock, castling rights and en passant target.
Explain any relevant history that the board cannot show, especially a prior
occurrence of a proposed destination. When comparing states with the same
board, label the differences explicitly. Definitions and general arguments
without a concrete position need no diagram.

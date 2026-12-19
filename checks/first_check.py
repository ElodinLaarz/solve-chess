# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Replay both sides of the first-check deadline with python-chess."""

from collections import Counter
from pathlib import Path
import sys

import chess


def verify(stream):
    """At each choice read one move. At opponent turns try every legal move."""
    board = chess.Board()
    totals = Counter()

    def choice():
        token = next(stream, "").strip()
        if not token:
            raise ValueError(f"Missing move at {board.fen()}")
        move = chess.Move.from_uci(token)
        if not board.is_legal(move):
            raise ValueError(f"Illegal move {token} at {board.fen()}")
        return move

    def opponent():
        return sorted(board.generate_legal_moves(), key=chess.Move.uci)

    def avoid(n):
        for move in opponent():
            board.push(move)
            totals["attacks"] += 1
            if board.is_check():
                raise ValueError(f"White checked early at {board.fen()}")
            if n > 1 and any(board.generate_legal_moves()):
                board.push(choice())
                totals["defenses"] += 1
                avoid(n - 1)
                board.pop()
            board.pop()

    def force(n):
        board.push(choice())
        totals["choices"] += 1
        if board.is_check():
            totals["checks"] += 1
        else:
            moves = opponent()
            if n <= 1 or not moves:
                raise ValueError(f"White failed to check at {board.fen()}")
            for reply in moves:
                board.push(reply)
                force(n - 1)
                board.pop()
        board.pop()

    avoid(4)
    force(5)
    if next(stream, None) is not None:
        raise ValueError("Extra moves after both plans")
    print(f"Verified {totals['defenses']} defenses against {totals['attacks']} attacks "
          f"through turn four, then {totals['choices']} White moves "
          f"ending in {totals['checks']} checks by turn five")


if __name__ == "__main__":
    with Path(sys.argv[1]).open(encoding="utf-8-sig") as plans:
        verify(plans)

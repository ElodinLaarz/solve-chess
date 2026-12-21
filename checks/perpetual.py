# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Check the first step of forced-cycle search on the opening exits."""

import argparse
from collections import Counter
import csv
from pathlib import Path

import chess

from sixth import allows_mate


def two_survivors(board):
    """Two moves avoiding immediate mate rule out the cycle test at this root."""
    count = 0
    for move in board.generate_legal_moves():
        board.push(move)
        safe = not allows_mate(board)
        board.pop()
        if safe:
            count += 1
            if count == 2:
                return True
    return False


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rows", type=Path, help="TSV from checks/replies.py")
    args = parser.parse_args()
    totals = Counter()
    with args.rows.open(encoding="utf-8-sig", newline="") as file:
        for side, kind, clock, line in csv.reader(file, delimiter="\t"):
            if kind != "exit":
                continue
            board = chess.Board()
            for move in line.split():
                board.push_uci(move)
            if board.halfmove_clock != int(clock) or board.turn != (side == "White"):
                raise ValueError(f"Wrong exit after {line}")
            if not two_survivors(board):
                raise ValueError(f"Investigate possible forced move after {line}")
            totals[side] += 1
    if totals != {"White": 30148, "Black": 30406}:
        raise ValueError(f"Unexpected exit totals {totals}")
    print(f"At all {sum(totals.values()):,} exits, at least two moves avoid immediate mate.")


if __name__ == "__main__":
    main()

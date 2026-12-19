# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Build a table of attacking turns. A reply can reuse any earlier layer."""

import argparse
import csv
from pathlib import Path
import sys

import chess

from direct import key
from sixth import read_rows


def insert(layer, board, line):
    k = key(board)
    old = layer.get(k)
    if old is None or board.halfmove_clock < old[0].halfmove_clock:
        layer[k] = (board.copy(stack=False), line)


def reaches(board, move, home):
    board.push(move)
    known = home.get(key(board))
    enough = known is not None and known[0].halfmove_clock <= board.halfmove_clock
    board.pop()
    return enough


def explore(path, side, out):
    tables = read_rows(path, side)
    prefix = ("g8f6", "f6g8") if side == "White" else ("g1f3", "f3g1")
    start = chess.Board()
    if side == "Black":
        start.push_uci("a2a3")
    layer = {}
    insert(layer, start, tuple(start.move_stack))
    home = {}
    counts = []
    for depth in range(4):
        # Match positions across different histories at the lowest clock.
        # An even earlier clock found in a later layer must be checked anew.
        home.update(layer)
        threats = {}
        for board, line in layer.values():
            for attack in board.generate_legal_moves():
                board.push(attack)
                insert(threats, board, line + (attack,))
                board.pop()

        layer = {}
        reused = 0
        for board, line in threats.values():
            if any(reaches(board, d, home) for d in board.generate_legal_moves()):
                reused += 1
                continue
            if depth < 2:
                reply = chess.Move.from_uci(prefix[depth])
            else:
                stage = "third" if depth == 2 else "fourth"
                reply = tables[stage][board.epd()][1]
            if reply not in board.legal_moves:
                raise ValueError(f"Illegal reply after {line}")
            board.push(reply)
            insert(layer, board, line + (reply,))
        counts.append((len(home), len(threats), reused, len(layer)))

    expected = {
        "White": [(1, 20, 0, 20), (21, 268, 1, 267),
                  (288, 3036, 20, 3016), (3304, 30799, 252, 30148)],
        "Black": [(1, 20, 0, 20), (21, 268, 1, 267),
                  (288, 3044, 20, 3024), (3312, 31060, 253, 30406)],
    }
    if counts != expected[side]:
        raise ValueError(f"Unexpected layers against {side}, {counts}")
    print(f"Against {side}, {len(home):,} internal positions and {len(layer):,} exits",
          file=sys.stderr)
    for kind, table in [("home", home), ("exit", layer)]:
        for board, line in table.values():
            out.writerow([side, kind, board.halfmove_clock, " ".join(m.uci() for m in line)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rows", type=Path, help="TSV from tools/FifthExport.lean")
    args = parser.parse_args()
    out = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    for side in ("White", "Black"):
        explore(args.rows, side, out)


if __name__ == "__main__":
    main()

# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Compare the independent move generator with python-chess on every exit."""

import csv
from itertools import zip_longest
from pathlib import Path
import sys

import chess

from develop import material


def exits(rows):
    for side, kind, clock, line in csv.reader(rows, delimiter="\t"):
        if side != "White" or kind not in ("home", "exit", "guard"):
            raise ValueError(f"Invalid row at {line}")
        if kind == "exit":
            board = chess.Board()
            for token in line.split():
                board.push_uci(token)
            if not board.turn or board.halfmove_clock != int(clock):
                raise ValueError(f"Invalid exit at {line}")
            yield board


def recovers(board, square):
    """Recount material after each legal recapture, including any promotion."""
    if material(board) >= -1:
        return True
    for reply in board.generate_legal_captures(to_mask=chess.BB_SQUARES[square]):
        board.push(reply)
        ok = material(board) >= -1
        board.pop()
        if ok:
            return True
    return False


def compare(rows, audit, require_material=True):
    count = moves = replies = 0
    for board, record in zip_longest(exits(rows), audit):
        if board is None or record is None:
            raise ValueError("Unequal numbers of positions")
        if require_material and material(board) < -1:
            raise ValueError(f"Material deficit at {board.fen()}")
        expected = []
        for move in board.generate_legal_moves():
            capture = board.is_capture(move)
            board.push(move)
            check = "+" if board.is_check() else ""
            n = board.legal_moves.count()
            if check and not n:
                raise ValueError(f"Immediate mate at {board.fen()}")
            if require_material and capture and not recovers(board, move.to_square):
                raise ValueError(f"Unanswered capture at {board.fen()}")
            expected.append(f"{move}{check}={n}")
            moves += 1
            replies += n
            board.pop()
        if sorted(expected) != record.split():
            raise ValueError(f"Moves, checks or reply counts disagree at {board.fen()}")
        count += 1
    if not count:
        raise ValueError("No exits")
    print(f"Compared {count} exits, {moves} attacks and counts for {replies} replies")


def sustain(board, n, allowance):
    """Return a winning first move for this test, or None if every attack fails."""
    for move in sorted(board.generate_legal_moves(), key=lambda a: not board.gives_check(a)):
        board.push(move)
        left = allowance - (not board.is_check())
        if left >= 0:
            replies = list(board.generate_legal_moves())
            if not replies:
                success = board.is_check()
            elif n == 1:
                success = True
            else:
                for reply in replies:
                    board.push(reply)
                    escape = sustain(board, n - 1, left) is None
                    board.pop()
                    if escape:
                        break
                success = not escape
            if success:
                board.pop()
                return move
        board.pop()
    return None


def pursuit(rows):
    board, = exits(rows)
    if [m.uci() for m in board.move_stack] != "g1h3 e7e5 h3g5 b8c6 c2c3 g8f6 d1b3 e8e7".split():
        raise ValueError("The longest attack moved to a different exit")
    if sustain(board, 6, 1) != chess.Move.from_uci("b3f7") or sustain(board, 7, 1) is not None:
        raise ValueError("Unexpected duration of the checking attack")
    print("Verified a six-turn attack and its seventh-turn limit")


if __name__ == "__main__":
    if sys.argv[1] == "--pursuit":
        with Path(sys.argv[2]).open(encoding="utf-8-sig") as rows:
            pursuit(rows)
    else:
        book, records, *options = sys.argv[1:]
        if options not in ([], ["--allow-material-loss"]):
            raise ValueError("Expected BOOK AUDIT [--allow-material-loss]")
        with Path(book).open(encoding="utf-8-sig") as rows, \
                Path(records).open(encoding="utf-8-sig") as audit:
            compare(rows, audit, require_material=not options)

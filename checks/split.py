# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Compare the two move orders on every file, then export one d-file defense."""

import csv
import sys

import chess

from direct import key
from replies import insert
from sixth import allows_mate


def opening(file):
    """Keep one representative of each pair. Compare legal EP, clocks and history."""
    start = chess.Board()
    short = start.copy()
    short.push_uci(f"{file}2{file}3")
    replies = set(short.legal_moves)
    layer = {}
    for move in start.legal_moves:
        direct = start.copy()
        direct.push(move)
        direct.push_uci(f"{file}7{file}5")
        delayed = short.copy()
        reflected = chess.Move(chess.square_mirror(move.from_square),
                               chess.square_mirror(move.to_square))
        replies.remove(reflected)
        delayed.push_uci(reflected.uci())
        delayed.push_uci(f"{file}3{file}4")
        if (key(direct) != key(delayed.mirror()) or
                direct.halfmove_clock or delayed.halfmove_clock or
                direct.ep_square is None or delayed.ep_square is not None or
                direct.has_legal_en_passant() or
                direct.is_repetition(2) or delayed.is_repetition(2)):
            raise ValueError(f"Move orders differ on file {file} after {move}")
        insert(layer, direct, tuple(direct.move_stack))
    if replies or len(layer) != 20:
        raise ValueError(f"Incomplete move pairing on file {file}")
    return layer


# A search heuristic only. Favor material gains and common developing
# moves so that move orders often converge. It can sacrifice material.
PLAN = ("c7c6", "e7e6", "g8f6", "f8e7")
# A legal king capture cannot be recaptured, so its exchange cost is zero.
VALUE = (0, 1, 3, 3, 5, 9, 0)


def defend(board):
    def priority(move):
        target = board.piece_type_at(move.to_square)
        gain = VALUE[target or 0] - VALUE[board.piece_type_at(move.from_square)]
        if gain >= 2:
            return 0, -gain
        if move.uci() in PLAN:
            return 1, PLAN.index(move.uci())
        if target:
            return 2, -gain
        return 3, 0

    for reply in sorted(board.legal_moves, key=priority):
        board.push(reply)
        mate = allows_mate(board)
        board.pop()
        if not mate:
            return reply
    raise ValueError(f"No reply avoids immediate mate at {board.epd()}")


def main():
    starts = {file: opening(file) for file in chess.FILE_NAMES}
    layer = starts["d"]
    home = {}
    for expected in (269, 3020, 30715):
        if home.keys() & layer.keys():
            raise ValueError("A transposition crosses layers. Recheck the minimum clock.")
        home.update(layer)
        attacks = {}
        for board, line in layer.values():
            for move in board.generate_legal_moves():
                board.push(move)
                insert(attacks, board, line + (move,))
                board.pop()
        layer = {}
        for board, line in attacks.values():
            reply = defend(board)
            board.push(reply)
            insert(layer, board, line + (reply,))
        if len(layer) != expected:
            raise ValueError(f"Expected {expected} positions, found {len(layer)}")

    print(f"Eight paired openings. The d-file table has {len(home):,} internal "
          f"positions and {len(layer):,} exits.", file=sys.stderr)
    out = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    for kind, rows in [("home", home), ("exit", layer)]:
        for board, line in rows.values():
            out.writerow(["White", kind, board.halfmove_clock, " ".join(m.uci() for m in line)])


if __name__ == "__main__":
    main()

# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Independently replay every attack against the exported opening policies.

Run after `lake exe cuts --rows > .lake/cuts.tsv`. Each position key
includes legal en passant and castling rights. We check every original
path, including those merged by the exporter, and one more attacking
turn after each prescribed defense.
"""

from pathlib import Path
import sys

import chess


def key(board):
    return tuple(board.fen(en_passant="legal").split()[:4])


def check(condition, message):
    if not condition:
        raise ValueError(message)


def read_export(path):
    requests = {"White": {}, "Black": {}}
    for line in path.read_text(encoding="utf-8-sig").splitlines():
        if not line.startswith("cut\t"):
            continue
        _, side, clock, moves, reply = line.split("\t")
        board = chess.Board()
        for uci in moves.split():
            board.push_uci(uci)
        check(board.halfmove_clock == int(clock), f"Wrong clock after {moves}")
        pos = key(board)
        check(pos not in requests[side], f"Duplicate key after {moves}")
        requests[side][pos] = (int(clock), moves, reply)
    return requests


def verify(side, requests):
    attack = side == "White"
    depth = 5 if attack else 6
    board = chess.Board()
    minimum = {}
    samples = set()
    paths = replies = 0

    def walk(remaining):
        nonlocal paths, replies
        if remaining:
            check(not board.is_game_over(), f"Early ending at {board.fen()}")
            if board.turn == attack:
                moves = list(board.legal_moves)
            else:
                home, out = ("g1", "f3") if board.turn else ("g8", "f6")
                knight = chess.Piece(chess.KNIGHT, board.turn)
                forward = board.piece_at(chess.parse_square(home)) == knight
                moves = [board.parse_uci(home + out if forward else out + home)]
            for move in moves:
                board.push(move)
                walk(remaining - 1)
                board.pop()
            return

        paths += 1
        pos = key(board)
        check(pos in requests, f"Missing endpoint {pos}")
        clock, sample, reply = requests[pos]
        minimum[pos] = min(minimum.get(pos, board.halfmove_clock), board.halfmove_clock)
        check(clock <= board.halfmove_clock, f"Clock too high at {pos}")
        if sample == " ".join(m.uci() for m in board.move_stack):
            samples.add(pos)
        check(not board.is_game_over(), f"Terminal endpoint {pos}")
        board.push_uci(reply)
        for move in list(board.legal_moves):
            board.push(move)
            replies += 1
            if board.is_checkmate():
                raise ValueError(f"Mate after {pos}, {reply}, {move}")
            board.pop()
        board.pop()

    walk(depth)
    check(samples == requests.keys(), "Export contains an off-policy path or an extra entry")
    check(minimum == {k: v[0] for k, v in requests.items()}, "Mismatched minimum clocks")
    print(f"Against {side}: {paths} paths, {len(requests)} keys, "
          f"{replies} final attacking moves, no mates")


if __name__ == "__main__":
    source = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(".lake/cuts.tsv")
    for attacker, entries in read_export(source).items():
        verify(attacker, entries)

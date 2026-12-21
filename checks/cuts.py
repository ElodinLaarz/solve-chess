# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Independently replay every attack against the exported opening policies.

Use the output of `lake exe cuts --rows` or `lake exe cuts --shelter --rows`.
Each key includes legal en passant and castling rights. Check every
original path and the minimum clock even when the exporter merged
transpositions. Check the final attacks once per key in shelter mode.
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
    requests = {tag: {"White": {}, "Black": {}} for tag in ("cut", "third")}
    for line in path.read_text(encoding="utf-8-sig").splitlines():
        if not line.startswith(("cut\t", "third\t")):
            continue
        tag, side, clock, moves, reply = line.split("\t")
        board = chess.Board()
        for uci in moves.split():
            board.push_uci(uci)
        check(board.halfmove_clock == int(clock), f"Wrong clock after {moves}")
        pos = key(board)
        check(pos not in requests[tag][side], f"Duplicate key after {moves}")
        requests[tag][side][pos] = (int(clock), moves, reply)
    return requests


def verify(side, requests, third):
    attack = side == "White"
    depth = 5 if attack else 6
    board = chess.Board()
    minimum = {}
    samples = set()
    third_minimum = {}
    third_samples = set()
    counted = set()
    paths = replies = exceptions = 0

    def walk(remaining):
        nonlocal exceptions
        if remaining:
            check(not board.is_game_over(), f"Early ending at {board.fen()}")
            if board.turn == attack:
                moves = list(board.legal_moves)
            elif third and not board.move_stack:
                moves = [board.parse_uci("a2a3")]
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

        if not third:
            finish()
            return
        _, reply = lookup(third, third_minimum, third_samples)
        if reply != ("g8h6" if attack else "g1h3"):
            exceptions += 1
        board.push_uci(reply)
        check(not board.is_game_over(), f"Early ending at {board.fen()}")
        for move in list(board.legal_moves):
            board.push(move)
            finish()
            board.pop()
        board.pop()

    def lookup(entries, clocks, seen):
        pos = key(board)
        check(pos in entries, f"Missing endpoint {pos}")
        clock, sample, reply = entries[pos]
        clocks[pos] = min(clocks.get(pos, board.halfmove_clock), board.halfmove_clock)
        check(clock <= board.halfmove_clock, f"Clock too high at {pos}")
        if pos not in seen and sample == " ".join(m.uci() for m in board.move_stack):
            seen.add(pos)
        return pos, reply

    def finish():
        nonlocal paths, replies
        paths += 1
        pos, reply = lookup(requests, minimum, samples)
        if third and pos in counted:
            return
        check(not board.is_game_over(), f"Terminal endpoint {pos}")
        board.push_uci(reply)
        moves = list(board.legal_moves)
        counted.add(pos)
        replies += len(moves)
        for move in moves:
            board.push(move)
            if board.is_checkmate():
                raise ValueError(f"Mate after {pos}, {reply}, {move}")
            board.pop()
        board.pop()

    walk(depth)
    for entries, seen, clocks in [(third, third_samples, third_minimum), (requests, samples, minimum)]:
        check(seen == entries.keys(), "Export contains an off-policy path or an extra entry")
        check(clocks == {k: v[0] for k, v in entries.items()}, "Mismatched minimum clocks")
    if third:
        print(f"Against {side} the defender changed the flank move on {exceptions} paths")
    print(f"Against {side} checked {paths} paths, {len(requests)} keys, "
          f"{replies} final attacking moves, no mates")


if __name__ == "__main__":
    source = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(".lake/cuts.tsv")
    export = read_export(source)
    check(bool(export["third"]["White"]) == bool(export["third"]["Black"]), "Missing third attack")
    for attacker, entries in export["cut"].items():
        verify(attacker, entries, export["third"][attacker])

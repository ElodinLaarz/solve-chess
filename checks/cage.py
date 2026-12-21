# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Independently replay both histories and the route to mate on full boards."""

from functools import cache
from pathlib import Path
import sys

import chess

from lines import flip
from loop_export import code


def excluded():
    """A White piece may not attack a protected square on the sparse board."""
    b = chess.Board(None)
    for name, piece in zip("c2 d2 e8 f7 d7 c5 d1".split(), "PPkppbQ", strict=True):
        b.set_piece_at(chess.parse_square(name), chess.Piece.from_symbol(piece))
    targets = chess.BB_F2 | chess.BB_D4 | chess.BB_E8
    bad = {}
    for kind in range(chess.PAWN, chess.QUEEN + 1):
        mask = 0
        for sq in list(chess.scan_forward(~b.occupied & chess.BB_ALL)):
            b.set_piece_at(sq, chess.Piece(kind, chess.WHITE))
            if b.attacks_mask(sq) & targets:
                mask |= chess.BB_SQUARES[sq]
            b.remove_piece_at(sq)
        bad[kind] = mask
    return bad


BAD = excluded()
FIXED = {chess.parse_square(sq): chess.Piece.from_symbol(p)
         for sq, p in zip("c2 d2 e8 f7 d7 c5 d1 e2 h4".split(), "PPkppbQKq", strict=True)}
HOLES = sum(chess.BB_SQUARES[chess.parse_square(s)] for s in "d3 d4 f2 g3 e3 e1".split())


def matches(b):
    if b.turn or b.occupied & HOLES or any(b.piece_at(s) != p for s, p in FIXED.items()):
        return False
    return all(not b.pieces_mask(kind, chess.WHITE) & forbidden for kind, forbidden in BAD.items())


@cache
def pair(word):
    m = chess.Move.from_uci(word)
    if not m:
        raise ValueError("Null move")
    return m, flip(m)


def push(b, move):
    if not b.is_legal(move):
        raise ValueError(f"Illegal {move} in {b.fen()}")
    b.push(move)


def witness(b, side):
    for word in ("h4g3", "d2d3", "g3f2"):
        push(b, pair(word)[side])
    if not b.is_checkmate():
        raise ValueError(f"No mate at {b.fen()}")
    for _ in range(3):
        b.pop()


def verify(source, output):
    b, t = chess.Board(), chess.Board()
    t.push_uci("e2e3")
    prev, seen = [], set()
    hits = 0
    with source.open(encoding="utf-8-sig") as f, output.open("w", newline="\n") as out:
        for row in f:
            words = row.split()
            if not 2 <= len(words) <= 13 or words[1] != "e7e5":
                raise ValueError("Bad opening")
            i = 0
            while i < min(len(prev), len(words)) and prev[i] == words[i]:
                i += 1
            for _ in range(len(prev) - i):
                b.pop()
                t.pop()
            for j in range(i, len(words)):
                direct, other = pair(words[j])
                push(b, direct)
                push(t, pair("e3e4")[0] if j == 1 else other)
            prev = words
            if not matches(b):
                continue
            if b.occupied.bit_count() != 32 or t.halfmove_clock != b.halfmove_clock:
                raise ValueError("Bad material or clock")
            if code(t) != code(b.mirror()):
                raise ValueError("Different position in the split opening")
            # At most 14 plies. A repeated position needs at least four plies
            # between occurrences. The Lean check also counts projected keys.
            witness(b, 0)
            witness(t, 1)
            hits += 1
            board = code(b) >> 12
            if board not in seen:
                out.write(f"{board}\n")
                seen.add(board)
    print(f"{hits} matching histories, {len(seen)} distinct boards")


if __name__ == "__main__":
    verify(*map(Path, sys.argv[1:]))

# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Run from solve-chess with uv run /path/to/audit_masks.py.

Check the lossless king-pair grouping and validate the examples in the
neighboring CSV against the certificate data. This does not replay the proofs.
"""
import csv
from pathlib import Path
import re

import chess


def tree(name, attacker):
    """Read generated Lean trees, checking that binary search finds every row."""
    definitions = {}
    for file in Path("Certs", name, attacker).glob("D*.lean"):
        for line in file.read_text(encoding="utf8").splitlines():
            if ": Tree :=" not in line:
                continue
            tokens = iter(re.findall(r"\.?\w+", line.split(":=")[1]))

            def node():
                token = next(tokens)
                if token == ".leaf":
                    return None
                if token == ".node":
                    return node(), int(next(tokens)), int(next(tokens)), node()
                return token

            definitions[line.split()[1]] = node()
            assert next(tokens, None) is None

    def walk(t):
        if isinstance(t, str):
            yield from walk(definitions[t])
        elif t:
            left, key, bound, right = t
            yield from walk(left)
            yield key, bound
            yield from walk(right)

    rows = list(walk("root"))
    assert all(a[0] < b[0] for a, b in zip(rows, rows[1:]))
    return dict(rows)


def group(rows):
    """One 4096-bit king-pair bitmap per pawn placement and all 12 key flag bits."""
    masks = {}
    full = set()
    for key, bound in rows.items():
        assert bound == 0
        board = f"{key >> 12:064x}"[::-1]
        assert set(board) <= set("0167c") and board.count("1") == board.count("7") == 1
        if board.count("6") == board.count("c") == 2:
            full.add(key >> 12)
        w, b = board.index("1"), board.index("7")
        base = key - (1 << (12 + 4*w)) - (7 << (12 + 4*b))
        masks[base] = masks.get(base, 0) | (1 << (64*w + b))

    recovered = set()
    for base, bits in masks.items():
        while bits:
            i = (bits & -bits).bit_length() - 1
            w, b = divmod(i, 64)
            recovered.add(base + (1 << (12 + 4*w)) + (7 << (12 + 4*b)))
            bits &= bits - 1
    assert recovered == rows.keys()
    return len(masks), len(full)


def code(board):
    """Replay.keyCode for the fresh examples, which have no rights or EP target."""
    assert board.is_valid() and not board.is_checkmate()
    assert board.halfmove_clock == 0 and not board.castling_rights and board.ep_square is None
    return int(not board.turn) + sum(
        ".KQRBNPkqrbnp".index(piece.symbol()) << (12 + 4*square)
        for square, piece in board.piece_map().items()
    )


def signature(board):
    return (board.turn, board.king(chess.WHITE), board.king(chess.BLACK),
            sorted(piece.symbol() for piece in board.piece_map().values()))


def main():
    for name in ["TwoPawn", "Adjacent", "FourPawn"]:
        holds = tree(name, "Black")
        buckets, full = group(holds)
        print(f"{name} White defense {len(holds):,} keys, {buckets:,} groups, "
              f"{len(holds)/buckets:.2f}x, {full:,} distinct six-piece boards")
    wins = tree("ThreePawn", "White")
    seen = set()
    with Path(__file__).with_name("mixed-pawns.csv").open(encoding="utf8") as data:
        rows = csv.reader(data)
        next(rows)
        for first, second, mixed, lower, reflected in rows:
            a, b, m = map(chess.Board, (first, second, mixed))
            assert signature(a) == signature(b) == signature(m)
            assert all(m.piece_at(s) in (a.piece_at(s), b.piece_at(s)) for s in chess.SQUARES)
            assert holds[code(a)] == holds[code(b)] == 0
            assert m.mirror().fen() == reflected
            assert wins[code(m.mirror())] == int(lower) > 0
            seen.add(code(m))
    assert len(seen) == 21
    print(f"Verified {len(seen)} distinct mixed positions against the two stored trees.")


if __name__ == "__main__":
    main()


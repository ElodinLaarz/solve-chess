# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Reproduce the development probe from solve-chess. This is a move oracle for tests only."""
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import argparse
import sys

import chess
from audit_masks import tree


def decode(k):
    if k & 4094:
        raise ValueError("Probe requires no rights or legal en passant")
    b = chess.Board(None)
    b.turn = not (k & 1)
    for i, v in enumerate(f"{k >> 12:064x}"[::-1]):
        if v != "0":
            b.set_piece_at(i, chess.Piece.from_symbol(".KQRBNPkqrbnp"[int(v, 16)]))
    if not b.is_valid():
        raise ValueError("Invalid probe position")
    return b


def build():
    data = tree("ThreePawn", "White")
    groups = defaultdict(list)
    for k in data:
        squares = f"{k >> 12:064x}"[::-1]
        if "2" not in squares:
            continue
        q = squares.index("2")
        occ = sum(1 << i for i, x in enumerate(squares) if x != "0")
        blocked = any(chess.between(q, i) & occ for i, x in enumerate(squares) if x not in "02")
        group = (occ.bit_count(), "b" if k & 1 else "w", int(blocked))
        groups[group].append(k)
    if len(data) != 90403 or len(groups) != 12 or sum(map(len, groups.values())) != 68156:
        raise ValueError("Expected the pinned ThreePawn.White tree")
    lines = ["pieces\tturn\tblocked\tkey\tqueen_attacks_hex\tlegal_uci"]
    for (n, turn, blocked), keys in sorted(groups.items()):
        ordered = sorted(keys, key=lambda k: sha256(f"slider-v1/{k}".encode()).digest())
        selected = 0
        for k in ordered:
            b = decode(k)
            moves = sorted(m.uci() for m in b.legal_moves)
            if not moves:
                continue
            q = b.pieces(chess.QUEEN, chess.WHITE)
            if len(q) != 1:
                raise ValueError("Expected exactly one white queen")
            attacks = b.attacks_mask(next(iter(q)))
            lines.append(f"{n}\t{turn}\t{blocked}\t{k}\t{attacks:016x}\t{' '.join(moves)}")
            selected += 1
            if selected == 32:
                break
        if selected != 32:
            raise ValueError("Short stratum")
    return ("\n".join(lines) + "\n").encode("ascii")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", type=Path, help="Write a new copy without overwriting any file")
    args = parser.parse_args()
    if not __debug__ or chess.__version__ != "1.11.2":
        sys.exit("Use Python without -O and chess 1.11.2")
    for family in ("TwoPawn", "Adjacent", "FourPawn"):
        for attacker in ("Black", "White"):
            keys = tree(family, attacker)
            if any(v or k & 30 or set(f"{k >> 12:x}") - set("0167c") for k, v in keys.items()):
                raise ValueError(f"Unexpected material, flags, or bound in {family}/{attacker}")
            print(f"{family}/{attacker} {len(keys)} keys, {sum(bool(k >> 5 & 127) for k in keys)} with EP")
    data = build()
    if args.write:
        with args.write.open("xb") as target:
            target.write(data)
    elif data != Path(__file__).with_name("slider.tsv").read_bytes():
        sys.exit("slider.tsv differs from regeneration")
    print("384 nonterminal positions", sha256(data).hexdigest())


if __name__ == "__main__":
    main()

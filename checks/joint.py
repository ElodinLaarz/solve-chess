# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Reconstruct the new checking trees and merge the existing library."""

import csv
from pathlib import Path
import sys

import chess

from close import register, write
from combine import table
from replies import insert


def ordered(rows):
    """Use the same row order as book.hpp so row indices cannot drift."""
    def sort_key(k):
        b, _ = rows[k]
        rights = sum(1 << i for i, square in enumerate([chess.A1, chess.H1, chess.A8, chess.H8])
                     if b.castling_rights & chess.BB_SQUARES[square])
        ep = b.ep_square + 1 if b.has_legal_en_passant() else 0
        return (b.occupied_co[chess.WHITE], b.pawns, b.knights, b.bishops, b.rooks,
                b.queens, b.kings, 128 * rights + 2 * ep + int(not b.turn))
    return {k: rows[k] for k in sorted(rows, key=sort_key)}


def internal(path):
    home, guards = {}, {}
    with path.open(encoding="utf-8-sig", newline="") as f:
        for side, kind, clock, text in csv.reader(f, delimiter="\t"):
            b = chess.Board()
            for m in text.split():
                b.push_uci(m)
            if (side != "White" or kind not in ("home", "guard") or not b.turn
                    or int(clock) != b.halfmove_clock):
                raise ValueError(f"Bad internal row at {text}")
            insert(guards if kind == "guard" else home, b, tuple(b.move_stack))
    if not home or not guards:
        raise ValueError("Incomplete internal rows")
    return home, guards


def library(path):
    """Recover all positions after a Black reply in the checked lines."""
    rows = {}
    with path.open(encoding="utf-8-sig", newline="") as f:
        for _, color, start, text in csv.reader(f, delimiter="\t"):
            if color != "Black":
                continue
            b = chess.Board()
            for j, m in enumerate(text.split(), 1):
                b.push_uci(m)
                if j >= int(start) and b.turn:
                    insert(rows, b, tuple(b.move_stack))
            if not b.is_checkmate():
                raise ValueError(f"Expected a mating line at {text}")
    if not rows:
        raise ValueError("Missing counterattack library")
    return rows


def main():
    source, attacks, played, previous, solved, plans = map(Path, sys.argv[1:])
    home, guards = internal(source)
    existing = library(played)
    earlier = guards.keys() | existing.keys()
    covered = register(attacks, plans, namespace="Joint", generator="joint.py", known=earlier)
    fresh = covered.keys() - earlier
    print(f"{len(fresh)} new protected keys, "
          f"{sum(not covered[k][0].is_checkmate() for k in fresh)} live", file=sys.stderr)
    if not covered:
        raise ValueError("No additional attacks")
    guards.update(covered)
    for b, line in existing.values():
        insert(guards, b, line)
    for k in guards:
        home.pop(k, None)
    # These old exits are only tie breakers for the new cover search.
    prior = table(solved)
    if not prior.keys() <= guards.keys():
        raise ValueError("A previously solved key is missing from the guards")
    preferences = {k: (b, tuple(b.move_stack)) for k, b in table(previous).items() if k not in prior}
    write(ordered(home), preferences, ordered(guards))


if __name__ == "__main__":
    main()

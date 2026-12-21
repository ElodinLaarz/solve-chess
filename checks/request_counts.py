# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Count direct keys by ply and fingerprint the paired request list."""

from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
import sys

import chess

from direct import key


def counts(folder):
    levels = defaultdict(set)
    board = chess.Board()
    for first in list(board.generate_legal_moves()):
        board.push(first)
        levels[1].add(key(board))
        board.pop()
    for line in (folder / "family-graph.tsv").read_text(encoding="utf-8-sig").splitlines():
        _, _, path = line.split("\t")
        board = chess.Board()
        for move in path.split():
            board.push_uci(move)
        n = board.ply()
        levels[n].add(key(board))
        for attack in list(board.generate_legal_moves()):
            board.push(attack)
            levels[n + 1].add(key(board))
            board.pop()
    for n in range(1, 10):
        print(f"ply {n}: {len(levels[n])} distinct keys")


def fingerprint(file):
    rows = file.read_text(encoding="utf-8-sig").splitlines()
    counts = Counter()
    for row in rows:
        clock, path = row.split("\t")
        if not clock.isdecimal():
            raise ValueError(f"Bad clock in {row}")
        counts[len(path.split())] += 1
    if counts != {9: 110470, 10: 46340}:
        raise ValueError(f"Wrong request types: {counts}")
    digest = sha256()
    for row in sorted(rows):
        digest.update((row + "\n").encode("ascii"))
    print(f"{digest.hexdigest()}  {file.name} (sorted, LF)")
    if digest.hexdigest() != "71f0247557857bd8c1769eba2843ff3311fa14357e56782fadae1a1a0f219aef":
        raise ValueError("The final set of request lines or clocks has changed")


if __name__ == "__main__":
    folder = Path(sys.argv[1])
    fingerprint(folder / "fold-final.tsv")
    counts(folder)

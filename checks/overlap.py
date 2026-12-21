# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Audit the changed exits and the shared losing continuation."""

from pathlib import Path
import sys

import chess

from combine import table
from covers import compare
from develop import balanced
from direct import key
from lines import split


def after(path):
    b = chess.Board()
    for word in path.split():
        b.push_uci(word)
    return b


def choices(b):
    rows = {}
    for m in b.generate_legal_moves():
        b.push(m)
        rows[key(b)] = b.copy()
        b.pop()
    return rows


def replay(b, moves):
    if b.halfmove_clock != 6 or b.is_repetition(2) or b.can_claim_draw():
        raise ValueError("Wrong clock or repetition history")
    for i, m in enumerate(moves.split()):
        if i == 1 and b.legal_moves.count() != 1:
            raise ValueError("Unexpected escape")
        b.push_uci(m)
    if not b.is_checkmate():
        raise ValueError("Expected checkmate")


def traps():
    a = choices(after("e2e3 e7e5 f1d3 f8b4 d1f3 b8c6 d3g6"))
    b = choices(after("e2e3 e7e5 f1d3 f8b4 d3g6 d8h4 d1f3"))
    short, long = (key(after("e2e3 e7e5 f1d3 f8b4 d1f3 b8c6 d3g6 " + m)) for m in ["c6b8", "d8h4"])
    if (len(a), len(b), a.keys() & b.keys()) != (33, 44, {short, long}):
        raise ValueError("Unexpected common destinations")
    for row in [a, b]:
        replay(split(row[short]), "f6f2")
        replay(split(row[long]), "f6f2 e1d1 f2e1")
        replay(row[short], "f3f7")
        replay(row[long], "f3f7 e8d8 f7e8")
    return long


def early(path):
    rows = set()
    for row in path.read_text(encoding="utf-8-sig").splitlines():
        _, kind, _, line = row.split("\t")
        if kind == "home" and len(line.split()) <= 4:
            rows.add(row)
    return rows


def main():
    root = Path(sys.argv[1])
    fixed = early(root / "compact.tsv")
    if len(fixed) != 285 or early(root / "joint.tsv") != fixed:
        raise ValueError("The first two replies changed")
    prior = table(root / "all-wins.tsv")
    loss = traps()
    repaired = []
    for old, new, sizes, delta in [
        ("tactical", "queen", (19793, 19794), (7962, 7052, 7, 12625, 110)),
        ("material", "queen-material", (20160, 20161), (8155, 7171, 10, 12865, 115)),
    ]:
        previous = table(root / f"{old}-book.tsv")
        live = {k: b for k, b in previous.items() if k not in prior}
        before = table(root / f"{old}-joint-book.tsv")
        after = table(root / f"{new}-joint-book.tsv")
        if (len(before), len(after)) != sizes or before.keys() - after.keys() != {loss}:
            raise ValueError("The repair must remove exactly the forced loss")
        compare(old, live, after, delta)
        repaired.append(after)
    queen, material = repaired
    compare("Material to queen", material, queen, (729, 362, 0, 19432, 0))
    if sum(not balanced(b) for b in queen.values()) != 361 or not all(map(balanced, material.values())):
        raise ValueError("Material checks changed")


if __name__ == "__main__":
    main()

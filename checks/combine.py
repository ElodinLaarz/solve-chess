# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Rebuild the alternate certificates and compare exits by key and clock."""

from collections import Counter
from pathlib import Path
import sys

from close import export
from direct import key
from finish import defend
from rush import exits


def table(path):
    rows = {}
    with path.open(encoding="utf-8-sig") as f:
        for board in exits(f):
            k = key(board)
            if k in rows:
                raise ValueError(f"Repeated exit at {board.fen()}")
            rows[k] = board
    if not rows:
        raise ValueError(f"No exits in {path}")
    return rows


def certificates(rows, out):
    cases = []
    for b in rows.values():
        for depth in range(7):
            tree = defend(b, depth)
            if tree is not None:
                break
        else:
            raise ValueError(f"Missing certificate at {b.fen()}")
        cases.append((tuple(b.move_stack), depth, tree))
    export(cases, out, namespace="Alternate", generator="combine.py")


def compare(old, book, other, solved):
    shared = old.keys() & book.keys()
    clocks = Counter((book[k].halfmove_clock > old[k].halfmove_clock) -
                     (book[k].halfmove_clock < old[k].halfmove_clock) for k in shared)
    print(f"Earlier book: {len(old)} exits, {len(old) - len(shared)} avoided")
    print(f"New book: {len(book)} exits, {len(book) - len(shared)} new")
    print(f"Shared keys: {len(shared)}, clocks lower {clocks[-1]}, "
          f"unchanged {clocks[0]}, higher {clocks[1]}")
    print(f"Of the {len(solved)} wins, {len(solved.keys() & shared)} also appeared in the earlier book")
    overlapping = other.keys() & book.keys()
    for k in overlapping:
        if other[k].move_stack != book[k].move_stack:
            raise ValueError("Shared proof has a different opening history")
    if overlapping != other.keys() & solved.keys() or not solved.keys() <= book.keys():
        raise ValueError("Mismatched sets of solutions")
    print(f"Fixed book: {len(overlapping)} alternate matches, "
          f"{len(solved) - len(overlapping)} additional, {len(book) - len(solved)} remaining")
    print("Solved clocks", sorted(Counter(b.halfmove_clock for b in solved.values()).items()))


if __name__ == "__main__":
    before, fixed, alternate, extra, output = map(Path, sys.argv[1:])
    other = table(alternate)
    compare(table(before), table(fixed), other, table(extra))
    certificates(other, output)

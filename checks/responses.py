# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Regenerate the open attacks with python-chess and check minimum clocks."""

from pathlib import Path
import sys

from direct import key
from lines import split
from overlap import after
from quiet import read


def rows(folder, stem):
    result = {}
    for row in (folder / (stem + "-revised.tsv")).read_text(encoding="utf-8-sig").splitlines():
        who, kind, clock, line = row.split("\t")
        if who != "White" or kind != "exit" or len(line.split()) != 8 or line in result:
            raise ValueError(row)
        result[line] = int(clock)
    return result


def check(folder, plans, stem):
    exits = rows(folder, stem)
    boards = {}
    needed = {}
    largest = {}
    used = set()
    singles = set()
    hits = total = 0
    for line, clock in exits.items():
        b = after(line)
        if b.halfmove_clock != clock:
            raise ValueError(line)
        split(b)
        boards[line] = b.copy(stack=False)
        answers = plans.get(tuple(b.move_stack), {})
        legal = list(b.legal_moves)
        if answers.keys() - set(legal):
            raise ValueError("Refutation of an illegal move")
        if len(legal) == len(answers) + 1 and answers:
            singles.add(line)
        for move in legal:
            b.push(move)
            k, n = key(b), b.halfmove_clock
            total += 1
            if move in answers:
                used.add(k)
                hits += 1
            else:
                needed[k] = min(needed.get(k, n), n)
                largest[k] = max(largest.get(k, n), n)
            b.pop()
    if used & needed.keys():
        raise ValueError("A transposition missed a refutation")
    size = len(needed)
    different = sum(n != largest[k] for k, n in needed.items())
    with (folder / (stem + "-responses.tsv")).open(encoding="utf-8-sig") as f:
        for row in f:
            clock, path = row.rstrip().split("\t")
            parent, token = path.rsplit(" ", 1)
            if parent not in exits:
                raise ValueError(path)
            b = boards[parent]
            b.push_uci(token)
            if int(clock) != b.halfmove_clock or needed.pop(key(b), None) != int(clock):
                raise ValueError(f"Duplicate, unavailable or wrong clock at {path}")
            b.pop()
    if needed:
        raise ValueError(f"{len(needed)} missing responses")
    print(f"{stem} has {total} attacks, {hits} refuted at {len(used)} keys, "
          f"{size} remaining, {different} reached at different clocks, {len(singles)} single choices")
    return singles


def main(folder):
    plans = read(folder / "escape.txt")
    a, b = rows(folder, "queen"), rows(folder, "queen-material")
    paths = a.keys() | b.keys()
    if any(" ".join(m.uci() for m in ms) not in paths for ms in plans):
        raise ValueError("Refutation outside the two plans")
    left = check(folder, plans, "queen")
    right = check(folder, plans, "queen-material")
    print(f"{len(left | right)} single choices across both plans, {len(left & right)} in common")


if __name__ == "__main__":
    main(Path(sys.argv[1]))

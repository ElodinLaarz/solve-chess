# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Check both histories and export the ranked plans in guide order."""

from collections import Counter
from pathlib import Path
import sys

from reuse_proof import win
from threats import collection


def build(source, guides, plan, folder):
    rows = source.read_text(encoding="utf-8-sig").splitlines()
    cases = {}
    extra = {}
    limit = None
    for line in guides.read_text(encoding="utf-8-sig").splitlines():
        if line.startswith("start\t"):
            _, limit, row = line.split("\t", 2)
        elif line.startswith("also\t") and limit is not None:
            _, row = line.split("\t", 1)
        else:
            continue
        if row in cases or row in extra:
            raise ValueError("Duplicate start")
        group = extra if line.startswith("also\t") else cases
        group[row] = (int(limit), [])
    cases.update(extra)
    seen = set()
    for line in plan.read_text(encoding="utf-8-sig").splitlines():
        tag, *moves = line.split()
        if tag == "hold":
            row = rows[int(moves[0])]
            if row in seen or row not in cases:
                raise ValueError("Unexpected start")
            seen.add(row)
            branches = cases[row][1]
        elif tag == "line" and seen:
            branches.append(moves)
        else:
            raise ValueError("Invalid plan")
    if not cases or seen != cases.keys():
        raise ValueError("Missing start")

    folder.mkdir(parents=True, exist_ok=True)
    depths = Counter()
    for i, (row, (limit, paths)) in enumerate(cases.items()):
        _, path = row.split("\t")
        if not paths:
            raise ValueError("Missing branches")
        n = win(folder, i, path, paths, quiet=limit)
        if n is None or n > 2 * limit - 1:
            raise ValueError("Missing mate within the promised deadline")
        depths[n] += 1
    print(f"Mate deadlines in plies {sorted(depths.items())}")
    print(f"Exported {len(cases)} pairs from {sum(len(ps) for _, ps in cases.values())} paths")
    for name, indices in [("All", range(len(cases))), ("Sample", [0, 45])]:
        text = collection([], indices)
        (folder / f"{name}.lean").write_text(text, encoding="utf-8", newline="\n")


if __name__ == "__main__":
    build(*map(Path, sys.argv[1:]))

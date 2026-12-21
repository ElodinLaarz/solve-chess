"""Select mating trees from checked defense plans for rankedReplay.

The resulting list is a proposal. Lean checks complete coverage, legal
histories, clocks, deadlines and the shared player in both orders.
"""

from pathlib import Path
import sys

from branches import start, push


def holds(file):
    current = None
    for row in file.read_text(encoding="utf-8-sig").splitlines():
        tag, *words = row.split()
        if tag == "hold":
            if current is not None:
                yield current, paths
            current = int(words[0])
            paths = []
        elif tag == "line":
            if current is None or not words or len(words) % 2 != 1:
                raise ValueError("Expected a path for an independent defense")
            paths.append(words)
        else:
            if current is not None:
                yield current, paths
            current = None
    if current is not None:
        yield current, paths


def all_mates(board, paths):
    if not paths:
        raise ValueError("Empty defense")
    for path in paths:
        leaf = board.copy(stack=False)
        for move in path:
            push(leaf, move)
        if not leaf.is_checkmate():
            return False
    return True


def collect(folder, files):
    if not files or len(files) % 2:
        raise ValueError("Expected pairs of request and plan files")
    folder.mkdir(exist_ok=True, parents=True)
    kept = skipped = 0
    with (folder / "timed.tsv").open("w", newline="\n") as roots, \
            (folder / "plan").open("w", newline="\n") as plans:
        for source, plan in zip(files[::2], files[1::2]):
            starts = source.read_text(encoding="utf-8-sig").splitlines()
            for i, paths in holds(plan):
                if not 0 <= i < len(starts):
                    raise ValueError("Invalid request index")
                clock, moves = starts[i].split("\t")
                if not all_mates(start(moves), paths):
                    skipped += 1
                    continue
                turns = (max(map(len, paths)) + 1) // 2
                print(turns, clock, moves, sep="\t", file=roots)
                print("hold", kept, file=plans)
                for path in paths:
                    print("line", *path, file=plans)
                kept += 1
    print(f"Selected {kept} mating trees, set aside {skipped} other defenses")


if __name__ == "__main__":
    collect(Path(sys.argv[1]), list(map(Path, sys.argv[2:])))

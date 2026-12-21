"""Collect candidate continuations from the earlier opening searches.

No clock, outcome or legality claim in this file is used by the proof.
The search replays each proposed move. Both checkers receive only the
latest request file and the resulting instructions.
"""
from pathlib import Path
import sys


def lines(file):
    with file.open(encoding="utf-8-sig") as stream:
        for line in stream:
            yield line.rstrip("\r\n")


def paths(file):
    for row in lines(file):
        yield row.rsplit("\t", 1)[-1]


def checking(path, words):
    tag = next(words)
    if tag in ("mate", "back"):
        yield path
        return
    for _ in range(int(tag)):
        yield from checking(f"{path} {next(words)} {next(words)}", words)


def opening(folder):
    for row in lines(Path("checks/check_runs.tsv")):
        path, first, _, _, tree = row.split("\t")
        yield from checking(f"{path} {first}", iter(tree.split()))
    yield from paths(folder / "queen-circuits.tsv")
    yield from paths(folder / "family-graph.tsv")
    yield from paths(folder / "family-links.tsv")
    for path, reply in zip(paths(folder / "family-left.tsv"), lines(folder / "fold.txt"), strict=True):
        if reply != "-":
            yield f"{path} {reply}"
    rows = list(paths(folder / "fold-left.tsv"))
    for line in lines(folder / "fold-links.txt"):
        tag, i, *moves = line.split()
        if tag == "reply":
            yield f"{rows[int(i)]} {moves[0]}"


def guards(folder):
    yield from lines(folder / "family-guard.txt")
    yield from lines(folder / "family-batch.txt")
    for line in lines(folder / "loops/all.txt"):
        if line.startswith("start\t"):
            path = line.split("\t")[-1]
        else:
            yield f"{path} {line}"
    rows = list(paths(folder / "loops/remaining.tsv"))
    for line in lines(folder / "sixth/proof.txt"):
        tag, i, move, *tail = line.split()
        if tag == "win":
            yield " ".join([rows[int(i)], move, *tail[1:]])


def routes(source, plan):
    rows = list(paths(source))
    for line in lines(plan):
        tag, *args = line.split()
        if tag in ("keep", "grant"):
            continue
        if tag in ("reply", "hold"):
            path = rows[int(args[0])]
            if tag == "reply":
                path += " " + args[1]
                yield path
        elif tag in ("via", "line"):
            yield " ".join([path, *args])
        else:
            raise ValueError(f"Unexpected instruction {tag}")


def candidates(folder):
    yield from opening(folder)
    yield from guards(folder)
    for source, plan in [
        ("sixth/remaining.tsv", "reuse/plan.txt"),
        ("reuse/remaining.tsv", "threats/full/paths.txt"),
        ("threats/full/remaining.tsv", "bridges/full/paths.txt"),
        ("bridges/full/after-mates.tsv", "bridges/full/plan.txt"),
        ("bridges/full/remaining.tsv", "guided/full/paths.txt"),
        ("converge/full/ext.tsv", "converge/full/plan.txt"),
        ("choices/full/ext.tsv", "choices/full/plan.txt"),
        ("choices/full/remaining.tsv", "allowance/full/once.out"),
    ]:
        yield from routes(folder / source, folder / plan)


def sample():
    """All second attacks, coalesced at the earliest clock, and one unused request."""
    import chess
    from direct import key
    from overlap import after

    rows = {}
    for first in chess.Board().legal_moves:
        start = f"{first.uci()} e7e5"
        b = after(start)
        for attack in b.legal_moves:
            path = f"{start} {attack.uci()}"
            q = after(path)
            k = key(q)
            entry = q.halfmove_clock, path
            rows[k] = min(entry, rows.get(k, entry))
    for n, path in rows.values():
        print(n, path, sep="\t")
    print(next(lines(Path("checks/rejoin_roots.tsv"))))


def report(folder, plan):
    from direct import key
    from lines import split
    from overlap import after

    previous = {
        key(after(p)) for stage in ("converge", "choices")
        for p in paths(folder / stage / "full/extra.tsv")
    }
    rows = list(paths(folder / "allowance/full/once.tsv"))
    arrivals = {}
    count = shared = checks = repeated = 0
    for line in lines(plan):
        if not line.startswith("reply "):
            continue
        _, index, reply = line.split()
        b = after(rows[int(index)])
        count += 1
        shared += key(b) in previous
        repeated += b.is_repetition(2) or split(b).is_repetition(2)
        b.push_uci(reply)
        checks += b.is_check()
        arrivals.setdefault(key(b), set()).add(b.halfmove_clock)
    different = sum(len(s) > 1 for s in arrivals.values())
    print(f"{count} returns including {shared} of {len(previous)} earlier targets")
    print(f"{checks} checks, {count - checks} non-checks, {repeated} repeated starts")
    print(f"{len(arrivals)} first destinations, {different} reached at multiple clocks")


if __name__ == "__main__":
    root = Path(sys.argv[1])
    if sys.argv[1:] == ["--sample"]:
        sample()
    elif len(sys.argv) == 2:
        for path in dict.fromkeys(candidates(root)):
            print(path)
    elif sys.argv[2] == "--circuits":
        for line in lines(root / "circuits.txt"):
            if line.startswith(("mate ", "back ")):
                print(line[5:])
    else:
        report(root, Path(sys.argv[2]))

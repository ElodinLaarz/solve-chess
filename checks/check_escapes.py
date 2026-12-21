# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Independently verify every check and legal escape in the negative certificates."""

from collections import Counter
from pathlib import Path
import sys

import chess

from direct import key
from overlap import after


def tree(b, tokens, budget):
    if not budget:
        raise ValueError("Escape exceeds its deadline")
    checks = {m for m in b.legal_moves if b.gives_check(m)}
    if len(checks) != int(next(tokens)):
        raise ValueError(f"Wrong number of checks at {b.fen()}")
    longest = 0
    while checks:
        m = chess.Move.from_uci(next(tokens))
        checks.remove(m)
        b.push(m)
        b.push_uci(next(tokens))
        longest = max(longest, tree(b, tokens, budget - 1))
        b.pop()
        b.pop()
    return longest + 1


def trace(path, cache):
    start, last = path.rsplit(" ", 1)
    if start not in cache:
        cache[start] = after(start).copy(stack=False)
    b = cache[start].copy(stack=False)
    b.push_uci(last)
    return b


def requests(source, cache):
    rows = {}
    with source.open(encoding="utf-8-sig") as f:
        for row in f:
            clock, path = row.rstrip().split("\t")
            b = trace(path, cache)
            k = key(b)
            if k in rows or int(clock) != b.halfmove_clock:
                raise ValueError(f"Repeated key or bad clock at {path}")
            rows[k] = int(clock)
    return rows


def audit(plans, folder):
    held = {}
    for row in plans.read_text(encoding="utf-8-sig").splitlines():
        path, _, _, _, t = row.split("\t")
        held[key(after(path))] = "return" if "back" in t else "mate"
    threats = set()
    for line in (folder / "threats.txt").read_text(encoding="utf-8-sig").splitlines():
        if len(line.split()) == 10:
            k = key(after(line.rsplit(" ", 1)[0]))
            if k in threats or k in held:
                raise ValueError("Duplicate threat or previously answered key")
            threats.add(k)
    needed, cache, expected = {}, {}, {}
    for stem in ("queen", "queen-material"):
        old = requests(folder / (stem + "-responses.tsv"), cache)
        remaining = {}
        solved = Counter()
        for k, clock in old.items():
            if k in held:
                solved[held[k]] += 1
            else:
                remaining[k] = clock
            needed[k] = min(needed.get(k, clock), clock)
        expected[stem] = remaining
        print(stem, dict(solved), "covered among", len(old), flush=True)
    for k in held:
        del needed[k]
    if not threats <= needed.keys():
        raise ValueError("Unrequested threat")
    counts = Counter()
    with (folder / "stops.tsv").open(encoding="utf-8-sig") as f:
        for row in f:
            clock, path, limit, data = row.rstrip().split("\t")
            b = trace(path, cache)
            if b.halfmove_clock != int(clock) or needed.pop(key(b), None) != int(clock):
                raise ValueError(f"Unsupported path or clock at {path}")
            tokens = iter(data.split())
            n = int(limit)
            if tree(b, tokens, n) != n or next(tokens, None) is not None:
                raise ValueError(f"Invalid deadline or trailing moves at {path}")
            counts[n] += 1
    if needed:
        raise ValueError(f"Missing {len(needed)} escape proofs")
    print("Verified", sum(counts.values()), "escape trees", sorted(counts.items()), flush=True)
    for stem, want in expected.items():
        if want != requests(folder / (stem + "-after-checks.tsv"), cache):
            raise ValueError(f"Changed requests or clocks for {stem}")
        for k in threats:
            want.pop(k, None)
        if want != requests(folder / (stem + "-after-threats.tsv"), cache):
            raise ValueError(f"Changed requests or clocks after the threats for {stem}")
        print(stem, len(want), "requests after threats")


if __name__ == "__main__":
    audit(*map(Path, sys.argv[1:]))

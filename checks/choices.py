# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Rebuild groups of checks whose surviving replies share destinations."""

from collections import Counter, defaultdict
from pathlib import Path
import sys

from converge import export
from direct import key
from overlap import after
from reuse_audit import move


def immediate(b):
    for m in b.legal_moves:
        if b.gives_check(m) and move(b, m.uci()).is_checkmate():
            return m.uci()
    return None


def groups(ends):
    """Two starts belong together if they share any destination, transitively."""
    incoming = defaultdict(set)
    for i, keys in ends.items():
        for k in keys:
            incoming[k].add(i)
    used = set()
    for first in ends:
        if first in used:
            continue
        keys = {}
        stack = [first]
        starts = []
        while stack:
            i = stack.pop()
            if i in used:
                continue
            used.add(i)
            starts.append(i)
            for k in ends[i]:
                if k not in keys:
                    keys[k] = None
                    stack.extend(sorted(incoming[k]))
        if len(starts) <= len(keys):
            raise ValueError("Group does not save any requests")
        yield sorted(starts), list(keys)


def generate(folder, source=None):
    folder.mkdir(parents=True, exist_ok=True)
    hints = Path("checks/choices.tsv").read_text(encoding="utf-8-sig").splitlines()
    wanted = [s.rsplit("\t", 1)[0] for s in hints]
    if len(set(wanted)) != len(wanted):
        raise ValueError("Duplicate start")
    rows = source.read_text(encoding="utf-8-sig").splitlines() if source else wanted
    indices = dict.fromkeys(wanted)
    for i, row in enumerate(rows):
        if row in indices:
            if indices[row] is not None:
                raise ValueError("Repeated input row")
            indices[row] = i

    ends, arrivals, replies = {}, {}, {}
    # Use hint order for ties and group traversal, even on a reordered input.
    for i, (row, hint) in enumerate(zip(wanted, hints)):
        index = indices[row]
        if index is None:
            raise ValueError("Missing start")
        _, path, d = hint.split("\t")
        q = move(after(path), d)
        if not q.turn or not q.is_check():
            raise ValueError("Expected check by Black")
        ends[i] = []
        replies[i] = [f"reply {index} {d}"]
        for a in sorted(m.uci() for m in q.legal_moves):
            p = move(q, a)
            if p.is_checkmate():
                raise ValueError("Allowed mate")
            mate = immediate(p)
            if mate:
                replies[i].append(f"via {a} {mate}")
                continue
            k = key(p)
            ends[i].append(k)
            arrival = p.halfmove_clock, i, f"{path} {d} {a}"
            if k not in arrivals or arrival < arrivals[k]:
                arrivals[k] = arrival
        if not 1 <= len(ends[i]) <= 3:
            raise ValueError("Unexpected number of surviving replies")

    plan, extra = [], []
    for starts, targets in groups(ends):
        for k in targets:
            clock, _, path = arrivals[k]
            plan.append(f"keep {len(rows)+len(extra)}")
            extra.append(f"{clock}\t{path}")
        for i in starts:
            plan.extend(replies[i])
    for name, lines in [("plan.txt", plan), ("ext.tsv", rows + extra), ("extra.tsv", extra)]:
        (folder / name).write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    print("Surviving replies", sorted(Counter(map(len, ends.values())).items()))
    print("Target clocks", sorted(Counter(v[0] for v in arrivals.values()).items()))
    export(folder, multiple=True)


if __name__ == "__main__":
    generate(*map(Path, sys.argv[1:]))

# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Reconstruct the new guards and independently audit the combined opening."""

from collections import Counter
from pathlib import Path
import sys

import chess

from check_run import mating_lines
from close import export, register, write
from combine import table
from develop import balanced
from direct import key
from joint import internal, ordered
from lines import flip
from overlap import after
from replies import insert
from returns import independent, paired, reply


def prepare(folder):
    home, guards = internal(folder / "press-home.tsv")
    extra = register(folder / "press-wins.txt", folder / "press-cases.lean",
                     namespace="Press", generator="family.py", known=guards)
    for b, line in extra.values():
        insert(guards, b, line)
    for k in guards:
        home.pop(k, None)
    prior = table(folder / "queen-material-joint-book.tsv")
    prefs = {k: (b, tuple(b.move_stack)) for k, b in prior.items() if k not in guards and k not in home}
    write(ordered(home), prefs, ordered(guards))


def lines(file):
    return file.read_text(encoding="utf-8-sig").splitlines()


def requests(file):
    """Check both histories, including fresh destinations and the effective en passant key."""
    cache = {}
    for line in lines(file):
        n, path = line.split("\t")
        start, attack = path.rsplit(" ", 1)
        if start not in cache:
            cache[start] = paired(start)
        a, b = cache[start]
        move = a.push_uci(attack)
        b.push_uci(flip(move).uci())
        if (len(a.move_stack) != 9 or a.halfmove_clock != int(n) or b.halfmove_clock != int(n)
                or a.is_repetition(2) or b.is_repetition(2) or key(a.mirror()) != key(b)):
            raise ValueError(f"Invalid pair at {path}")
        yield a
        a.pop()
        b.pop()


def wins(folder):
    entries = mating_lines(folder / "family-wins.txt", 7)
    if not entries:
        raise ValueError("Missing wins")
    print(len(entries), "independent mates", sorted(n + 1 for _, n, _ in entries.values()))
    short = sorted(p for p, (_, n, _) in entries.items() if n < 6)
    deep = sorted(entries.keys() - set(short))
    export([entries[p] for p in short], folder / "family-cases.lean", "Family", "family.py")
    (folder / "family-deep.lean").unlink(missing_ok=True)
    if deep:
        export([entries[p] for p in deep], folder / "family-deep.lean", "FamilyDeep", "family.py")
    # Search for cycles only at positions still needing a response.
    covered = set(entries)
    for line in lines(folder / "family-links.tsv"):
        _, kind, _, path = line.split("\t")
        if kind == "return":
            covered.add(path)
    with (folder / "family-pending.tsv").open("w", encoding="utf-8", newline="") as out:
        for line in lines(folder / "family-open.tsv"):
            if line.split("\t")[1] not in covered:
                out.write(line + "\n")


def audit(folder, stem):
    guards = {key(after(path)): 0 for path in lines(folder / (stem + "-guard.txt"))}
    guards.update(dict.fromkeys(table(folder / "queen-circuits.tsv"), 0))
    checking = {key(after(line.split("\t")[0])) for line in lines(Path("checks/check_runs.tsv"))}
    # Check the mates and cycles independently of the graph.
    # Each helper can depend on any of the remaining requests.
    discharged = set(independent(folder / (stem + "-loops.txt")))
    checking.update(discharged)
    for path in mating_lines(folder / (stem + "-wins.txt"), 7):
        k = key(after(path))
        discharged.add(k)
        checking.add(k)
    home = guards.copy()
    rows = []
    for line in lines(folder / (stem + "-graph.tsv")):
        kind, n, path = line.split("\t")
        b = paired(path)[0] if kind == "exit" else after(path)
        if (not b.turn or b.halfmove_clock != int(n) or key(b) in home
                or (kind == "exit" and not balanced(b))):
            raise ValueError(f"Invalid graph entry {line}")
        home[key(b)] = int(n)
        rows.append(b)
    local_count = len(rows)
    for line in lines(folder / (stem + "-links.tsv")):
        side, kind, n, path = line.split("\t")
        b = after(path)
        if side != "White" or b.halfmove_clock != int(n):
            raise ValueError(f"Wrong return clock at {path}")
        if kind == "helper" and b.turn and key(b) not in home:
            home[key(b)] = int(n)
            rows.append(b)
        elif kind == "return" and not b.turn:
            discharged.add(key(b))
        else:
            raise ValueError(f"Bad link at {path}")
    root = chess.Board()
    for first in root.generate_legal_moves():
        b = after(first.uci() + " e7e5")
        if home.get(key(b)) != 0:
            raise ValueError(f"Missing root at {first}")
    remaining = {}
    kept = lines(folder / (stem + "-left.tsv"))
    original = folder / (stem + "-open.tsv")
    expected = []
    for line, b in zip(lines(original), requests(original), strict=True):
        k = key(b)
        if k in discharged:
            discharged.remove(k)
            continue
        expected.append(line)
        if k in remaining:
            raise ValueError(f"Repeated request at {b.fen()}")
        remaining[k] = b.halfmove_clock
    if expected != kept or discharged:
        raise ValueError("Wrong list of remaining requests")
    used = set()
    for b in rows:
        for attack in b.generate_legal_moves():
            b.push(attack)
            k = key(b)
            if b.is_checkmate():
                raise ValueError(f"Attacker mate at {b.fen()}")
            if remaining.get(k, 150) <= b.halfmove_clock:
                used.add(k)
            elif k not in checking and not reply(b, home):
                raise ValueError(f"Uncovered attack at {b.fen()}")
            b.pop()
    if used != remaining.keys():
        raise ValueError("Unused request")
    print(stem, local_count, "local positions,", len(rows) - local_count, "helpers,",
          len(used), "paired requests", flush=True)

    # Hold the old requests fixed. Count only immediate moves into an
    # independently closed region here, never moves back into the graph.
    counts = Counter()
    for b in requests(folder / "queen-after-returns.tsv"):
        k = key(b)
        if k in remaining:
            delta = remaining[k] - b.halfmove_clock
            counts["same" if not delta else "earlier" if delta < 0 else "later"] += 1
        elif k in checking or reply(b, guards):
            counts["independent"] += 1
        else:
            counts["avoided"] += 1
    common = counts["same"] + counts["earlier"] + counts["later"]
    print(common, "shared,", len(remaining) - common, "new,", counts["independent"],
          "independent,", counts["avoided"], "avoided")
    print(counts["same"], "unchanged clocks,", counts["earlier"], "earlier,", counts["later"], "later")


if __name__ == "__main__":
    mode, path = sys.argv[1:]
    if mode == "--prepare":
        prepare(Path(path))
    elif mode == "--wins":
        wins(Path(path))
    else:
        audit(Path(path), mode)

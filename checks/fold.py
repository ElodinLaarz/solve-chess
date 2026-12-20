# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Independently reconstruct the two reductions of the paired fifth attacks."""

from collections import Counter
from functools import lru_cache
from pathlib import Path
import sys

from direct import key
from lines import flip
from overlap import after
from returns import paired, reply


def read(file):
    return file.read_text(encoding="utf-8-sig").splitlines()


def fold(folder):
    # The first visit fixes the output index. Later visits can replace
    # the witness with one at an earlier clock, keeping that index.
    parents = lru_cache(maxsize=2048)(paired)
    source, dest, uses = set(), {}, Counter()
    rows = []
    for row, choice in zip(read(folder / "family-left.tsv"), read(folder / "fold.txt"), strict=True):
        clock, path = row.split("\t")
        start, attack = path.rsplit(" ", 1)
        a, b = parents(start)
        if a.ply() != 8 or not a.turn:
            raise ValueError(f"Wrong parent at {start}")
        moves = (attack,) if choice == "-" else (attack, choice)
        for move in moves:
            d = a.push_uci(move)
            if not d or not b.is_legal(flip(d)):
                raise ValueError(f"Invalid move in the paired histories at {path}")
            b.push(flip(d))
            if key(a.mirror()) != key(b) or a.halfmove_clock != b.halfmove_clock:
                raise ValueError(f"Different keys or clocks at {path}")
            if not a.turn:
                if a.halfmove_clock != int(clock) or key(a) in source or a.is_checkmate():
                    raise ValueError(f"Invalid or repeated attack at {path}")
                source.add(key(a))
        if choice == "-":
            rows.append(row)
        else:
            k = key(a)
            uses[k] += 1
            i = dest.setdefault(k, len(rows))
            new = f"{a.halfmove_clock}\t{path} {choice}"
            if i == len(rows):
                rows.append(new)
            elif a.halfmove_clock < int(rows[i].split("\t")[0]):
                rows[i] = new
            a.pop()
            b.pop()
        a.pop()
        b.pop()
    if (len(source), sum(uses.values()), len(dest), len(rows)) != (212664, 101552, 46343, 157455):
        raise ValueError("Incorrect fold counts")
    if min(uses.values()) < 2 or rows != read(folder / "fold-left.tsv"):
        raise ValueError("Unshared reply or changed minimum-clock witness")
    return rows


def relay(folder, rows):
    # A retained White turn pays for each of its legal attacks. Use
    # only the specific attacks actually cited in the relay plan.
    omitted, via, local = set(), {}, {}

    def board(i):
        if not 0 <= i < len(rows):
            raise ValueError(f"Out of bounds row {i}")
        return after(rows[i].split("\t")[1])

    def include(b):
        k = key(b)
        if k not in local or b.halfmove_clock < local[k].halfmove_clock:
            local[k] = b.copy(stack=False)

    def advance(b, moves, line):
        if len(moves) != 1:
            raise ValueError(f"Expected one move at {line}")
        m = b.parse_uci(moves[0])
        if not m:
            raise ValueError(f"Null move at {line}")
        b.push(m)

    for line in read(folder / "fold-links.txt"):
        kind, number, *moves = line.split()
        i = int(number)
        b = board(i)
        if kind == "via":
            if not b.turn:
                raise ValueError(f"Invalid witness at {line}")
            advance(b, moves, line)
            if key(b) in via or b.is_checkmate():
                raise ValueError(f"Duplicate or losing witness at {line}")
            via[key(b)] = (i, b.halfmove_clock)
            continue
        if i in omitted:
            raise ValueError(f"Duplicate omission at {line}")
        omitted.add(i)
        if kind == "borrow" and not moves:
            continue
        include(b)
        if kind == "local" and not moves:
            continue
        if kind != "reply" or b.turn:
            raise ValueError(f"Invalid reply at {line}")
        advance(b, moves, line)
        include(b)

    retained = [row for i, row in enumerate(rows) if i not in omitted]
    if retained != read(folder / "fold-final.tsv") or any(i in omitted for i, _ in via.values()):
        raise ValueError("Missing retained row or witness")
    grants = {k: n for k, (_, n) in via.items()}
    for row in retained:
        clock, path = row.split("\t")
        k = key(after(path))
        grants[k] = min(int(clock), grants.get(k, 150))

    for b in list(local.values()):
        if b.turn:
            for a in list(b.legal_moves):
                b.push(a)
                if b.is_checkmate():
                    raise ValueError(f"Mating attack at {b.fen()}")
                if grants.get(key(b), 150) > b.halfmove_clock:
                    include(b)
                b.pop()
    for k, b in local.items():
        grants[k] = min(grants.get(k, 150), b.halfmove_clock)
    for b in local.values():
        if not b.turn and not reply(b, grants):
            raise ValueError(f"Missing local defense at {b.fen()}")
    for i in omitted:
        b = board(i)
        if grants.get(key(b), 150) > b.halfmove_clock:
            raise ValueError(f"Missing answer at {i}")
    if (len(local), len(via), len(retained)) != (1121, 1225, 156810):
        raise ValueError("Incorrect relay counts")
    print(f"Replayed both histories and checked {len(local)} local and {len(via)} borrowed keys")


if __name__ == "__main__":
    root = Path(sys.argv[1])
    relay(root, fold(root))

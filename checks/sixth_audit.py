# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Check the mating branches in both move orders and export the exact choices."""

from collections import Counter
from pathlib import Path
import sys

import chess

from direct import key
from escape import reflected, sole
from lines import flip, split
from overlap import after
from quiet import verify


def read(file):
    return file.read_text(encoding="utf-8-sig").splitlines()


def groups(plan):
    proposed = {}
    for row in read(plan):
        tag, index, attack, *rest = row.split()
        if tag == "back":
            continue
        if tag != "win" or len(rest) < 2 or len(rest) % 2:
            raise ValueError(f"Invalid mating line at {row}")
        deadline = int(rest[0])
        if deadline % 2 != 1 or deadline < len(rest) - 1:
            raise ValueError(f"Invalid deadline at {row}")
        depth, tree = proposed.setdefault((int(index), attack), (deadline, {}))
        if depth != deadline:
            raise ValueError("Inconsistent deadline")
        path = [attack, *rest[1:]]
        for i in range(0, len(path), 2):
            a, d = map(chess.Move.from_uci, path[i:i + 2])
            reply, tree = tree.setdefault(a, (d, {}))
            if reply != d:
                raise ValueError(f"Conflicting moves at {row}")
    return proposed


def expand(rows, plan, won, output):
    """Independently enumerate every attack, including transposed ones."""
    back = {}
    for row in read(plan):
        if row.startswith("back "):
            _, i, a, d = row.split()
            b = after(rows[int(i)].split("\t")[1] + " " + a)
            k = key(b)
            if k in back or k in won:
                raise ValueError("Repeated return or overlap")
            clock = b.halfmove_clock
            b.push_uci(d)
            back[k] = key(b), b.halfmove_clock, clock

    home = {}
    need = {}
    attacks = losses = returns = tightened = 0
    used = set()
    original = set()
    cross = set()
    remaining_ninth = set()
    for row in rows:
        clock, path = row.split("\t")
        b = after(path)
        other = split(b)
        if b.halfmove_clock != int(clock) or b.ply() not in (9, 10):
            raise ValueError(f"Invalid source at {path}")
        k = key(b)
        if k in original:
            raise ValueError(f"Repeated source at {path}")
        original.add(k)
        if not b.turn:
            if k in won or k in back:
                raise ValueError(f"Removed ninth ply request at {path}")
            remaining_ninth.add(k)
            # An eleventh ply can reach a ninth-ply key before its source
            # appears in the file. Keep the earliest clock in either order.
            old = need.get(k)
            if old is not None:
                cross.add(k)
            if old is None or old[0] > b.halfmove_clock:
                tightened += old is not None
                need[k] = b.halfmove_clock, path
            continue
        home[k] = b.halfmove_clock
        for a in list(b.legal_moves):
            attacks += 1
            b.push(a)
            other.push_uci(flip(a).uci())
            if b.halfmove_clock != other.halfmove_clock or key(b.mirror()) != key(other):
                raise ValueError(f"Unpaired move after {path} {a}")
            k = key(b)
            n = b.halfmove_clock
            if k in won:
                used.add(k)
                losses += 1
            elif k in back:
                if n < back[k][2]:
                    raise ValueError(f"Return needs an earlier clock at {path} {a}")
                used.add(k)
                returns += 1
            else:
                if k in remaining_ninth:
                    cross.add(k)
                old = need.get(k)
                if old is None or old[0] > n:
                    tightened += old is not None
                    need[k] = n, path + " " + a.uci()
            other.pop()
            b.pop()
    if used != won | back.keys():
        raise ValueError("Unreachable plan")
    for parent, clock, _ in back.values():
        if home[parent] > clock:
            raise ValueError("Clock too early to return")
    print(f"{attacks} attacks, {losses} mating edges, {returns} return edges, "
          f"{tightened} earlier clocks, {len(cross)} shared across depths, {len(need)} pending")
    expected = {f"{clock}\t{path}" for clock, path in need.values()}
    if len(expected) != len(need):
        raise ValueError("Duplicate histories")
    with output.open(encoding="utf-8-sig") as f:
        for line in f:
            expected.remove(line.rstrip("\n"))
    if expected:
        raise ValueError(f"Missing {len(expected)} histories")


def audit(src, plan, destination, output=None):
    rows = read(src)
    starts = read(Path(__file__).with_name("sixth_roots.tsv"))
    selected = {row: {} for row in starts}
    seen = set()
    depths = Counter()
    parents = set()
    for (i, attack), (limit, tree) in groups(plan).items():
        row = rows[i]
        clock, path = row.split("\t")
        b = after(path)
        if b.halfmove_clock != int(clock) or not b.turn:
            raise ValueError(f"Bad parent at {row}")
        other = split(b)
        (a, (d, child)), = tree.items()
        b.push_uci(a.uci())
        other.push_uci(flip(a).uci())
        if key(b) in seen or key(b.mirror()) != key(other) or b.halfmove_clock != other.halfmove_clock:
            raise ValueError(f"Repeated or unpaired win after {path} {attack}")
        seen.add(key(b))
        parents.add(i)
        if b.is_game_over(claim_draw=True) or other.is_game_over(claim_draw=True):
            raise ValueError("Premature ending")
        b.push_uci(d.uci())
        other.push_uci(flip(d).uci())
        depth = verify(b, child, limit)
        if 2 * depth + 1 > limit or depth != verify(other, reflected(child), limit):
            raise ValueError(f"Wrong mate depth at {row}")
        depths[depth + 1] += 1
        if row in selected:
            selected[row][a] = (tuple(b.move_stack), depth, child)
    singles = []
    for row, wins in selected.items():
        b = after(row.split("\t")[1])
        keep, = set(b.legal_moves) - wins.keys()
        singles.append((b.move_stack, keep, [wins[a] for a in sorted(wins, key=str)]))
    sole(singles, destination, family="SixthSole", scope=".AfterFive", generator="sixth_audit.py")
    if output is not None:
        expand(rows, plan, seen, output)
    print(f"{len(seen)} wins from {len(parents)} parents, depths {sorted(depths.items())}")


if __name__ == "__main__":
    audit(*map(Path, sys.argv[1:]))

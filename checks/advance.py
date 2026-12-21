"""Advance twelve paired requests and export their exact residual conditions."""

from collections import Counter
from pathlib import Path
import sys

import chess

from direct import key
from lines import flip, split
from loop_batch import line, move
from overlap import after
from reuse_proof import win
from threats import collection

DATA = Path(__file__).with_name("advance.tsv")


def row(b):
    return f"{b.halfmove_clock}\t" + " ".join(m.uci() for m in b.move_stack)


def fresh(b):
    seen = set()
    while True:
        if key(b) in seen:
            raise ValueError("Repeated key")
        seen.add(key(b))
        if not b.move_stack:
            return
        b.pop()


def expand():
    starts = {}
    children = {}
    for record in DATA.read_text().splitlines():
        clock, path, d, witness = record.split("\t")
        p = after(path)
        if (len(p.move_stack) != 11 or p.move_stack[1].uci() != "e7e5" or
                row(p) != f"{clock}\t{path}" or row(p) in starts):
            raise ValueError("Bad initial request")
        starts[row(p)] = d, witness
        p.push_uci(d)
        for a in p.legal_moves:
            p.push(a)
            t = split(p)
            fresh(t)
            fresh(p.copy())
            if a.promotion or p.is_checkmate():
                raise ValueError("Allowed promotion or mate")
            children.setdefault(key(p), []).append(row(p))
            p.pop()
    return starts, children


def lean(folder, starts, children, won):
    indices = {}
    for i, (r, (d, _)) in enumerate(starts.items()):
        indices[r.split("\t")[1] + " " + d] = i
    aliases = {}
    for group in children.values():
        canonical = min(group)
        for r in group:
            if r != canonical:
                if r.split("\t")[0] != canonical.split("\t")[0]:
                    raise ValueError("Different clocks at a shared attack")
                aliases[r] = canonical

    def identify(r):
        path, a = r.rsplit(" ", 1)
        return indices[path.split("\t")[1]], move(a)

    wins = [[] for _ in starts]
    copies = [[] for _ in starts]
    for k, r in enumerate(sorted(won)):
        i, a = identify(r)
        wins[i].append(f"({a}, attack{k})")
    for r, target in sorted(aliases.items()):
        i, a = identify(r)
        j, b = identify(target)
        copies[i].append(f"({a}, {j}, {b})")
    chunks = ["""import Collection
import SolveChess.Reflect.AdvanceBook

namespace SolveChess.Reflect.Split.Develop.AdvanceBook.Sample

open Threats.Collection Square

set_option maxHeartbeats 180000000
set_option maxRecDepth 36000
set_option Elab.async false
"""]
    for i, (r, (d, witness)) in enumerate(starts.items()):
        _, first, _, *tail = r.split()
        chunks.append(f"""def r{i} : Reply :=
  ⟨{move(first)}, {line(tail)}, {move(d)},
   {line(witness.split())}, [{', '.join(wins[i])}],
   [{', '.join(copies[i])}]⟩
""")
    chunks.append("def book := [" + ", ".join(f"r{i}" for i in range(len(starts))) + "]\n")
    for i in range(len(starts)):
        chunks.append(f"""theorem ready{i} : r{i}.prepared = true := by decide +kernel
theorem valid{i} : accounts book r{i} = true := by decide +kernel
""")
    chunks.append("end SolveChess.Reflect.Split.Develop.AdvanceBook.Sample\n")
    (folder / "Book.lean").write_text("\n".join(chunks), encoding="utf-8", newline="\n")


def solve(folder, starts, children, rows):
    won = {}
    current = None
    for record in (folder / "tree.txt").read_text().splitlines():
        kind, *ms = record.split()
        if kind == "hold":
            index = int(ms[0])
            if not 0 <= index < len(rows) or rows[index] in won:
                raise ValueError("Invalid or duplicate winning request")
            current = rows[index]
            won[current] = []
        elif kind == "line" and current is not None:
            won[current].append(ms)
        else:
            raise ValueError("Unexpected proof step")
    deadlines = Counter()
    for i, (r, paths) in enumerate(sorted(won.items())):
        if not paths:
            raise ValueError("Missing proof of mate")
        deadline = win(folder, i, r.split("\t")[1], paths, quiet=4)
        if not deadline:
            raise ValueError("No proof of mate")
        deadlines[deadline] += 1
    print("Mate deadlines", sorted(deadlines.items()))
    (folder / "Collection.lean").write_text(collection([], range(len(won))), encoding="utf-8", newline="\n")
    lean(folder, starts, children, won)
    return won


def level_for(b, side):
    values = {chess.PAWN: 1, chess.KNIGHT: 3, chess.BISHOP: 3, chess.ROOK: 5, chess.QUEEN: 9}
    return sum(v * (len(b.pieces(k, side)) - len(b.pieces(k, not side)))
               for k, v in values.items()) >= 0


def holds(b):
    """After an attack, allow one recapture at the attack's destination."""
    for d in b.legal_moves:
        q = b.copy(stack=False)
        q.push(d)
        if not level_for(q, b.turn):
            continue
        for a in q.legal_moves:
            r = q.copy(stack=False)
            r.push(a)
            if a.promotion or r.is_checkmate():
                break
            if not level_for(r, b.turn):
                for m in r.generate_legal_moves(to_mask=chess.BB_SQUARES[a.to_square]):
                    u = r.copy(stack=False)
                    u.push(m)
                    if level_for(u, b.turn):
                        break
                else:
                    break
        else:
            return True
    return False


def write(path, lines):
    path.write_text("".join(s + "\n" for s in lines), encoding="utf-8", newline="\n")


def replay(folder, starts, rows, won, source):
    base = list(starts) if source is None else source.read_text(encoding="utf-8-sig").splitlines()
    positions = {r: i for i, r in enumerate(base) if r in starts}
    if positions.keys() != starts.keys() or len(base) != len(set(base)):
        raise ValueError("Expected every starting request exactly once")
    joined = base + rows
    if len(joined) != len(set(joined)):
        raise ValueError("Duplicate request")
    steps = [f"reply {positions[r]} {d}" for r, (d, _) in starts.items()]
    for record in (folder / "tree.txt").read_text().splitlines():
        if record.startswith("hold "):
            _, i, path = record.split(" ", 2)
            record = f"hold {len(base) + int(i)} {path}"
        steps.append(record)
    for i, r in enumerate(rows, start=len(base)):
        if r not in won:
            steps.append(f"keep {i}")
    write(folder / "joined.tsv", joined)
    write(folder / "plan.txt", steps)
    pending = [r for r in rows if r not in won]
    replies = set()
    for r in pending:
        path = r.split("\t")[1]
        b = after(path)
        other = split(b)
        if not holds(b) or not holds(other):
            raise ValueError("Failed exchange test at " + r)
        moves = set(b.legal_moves)
        if moves != set(map(flip, other.legal_moves)):
            raise ValueError("Mismatched replies at " + r)
        replies.update(path + " " + m.uci() for m in moves)
    if len(replies) != 11318:
        raise ValueError("Unexpected number of candidate replies")
    write(folder / "replies.txt", sorted(replies))
    print(f"Checked exchanges at {len(pending)} remaining pairs")
    write(folder / "expected.tsv", [r for r in base if r not in starts] + pending)


if __name__ == "__main__":
    folder = Path(sys.argv[1])
    starts, children = expand()
    rows = sorted(min(group) for group in children.values())
    if (len(starts), sum(map(len, children.values())), len(rows)) != (12, 387, 383):
        raise ValueError("Changed set of seventh attacks")
    if sys.argv[2] == "expand":
        write(folder / "next.tsv", rows)
    elif sys.argv[2] == "check":
        if (folder / "next.tsv").read_text().splitlines() != rows:
            raise ValueError("Changed attack order")
        won = solve(folder, starts, children, rows)
        replay(folder, starts, rows, won, Path(sys.argv[3]) if len(sys.argv) > 3 else None)
    else:
        raise ValueError("Use expand or check")

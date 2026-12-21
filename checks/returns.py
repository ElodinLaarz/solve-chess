# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Replay the local defenses, the removed requests and both remaining histories."""

from pathlib import Path
import sys

import chess

from direct import key
from lines import flip, split
from overlap import after


def reply(b, table):
    for move in b.generate_legal_moves():
        b.push(move)
        ok = table.get(key(b), 150) <= b.halfmove_clock or b.is_checkmate()
        b.pop()
        if ok:
            return True
    return False


def independent(file):
    rows, starts = {}, {}
    for path in file.read_text(encoding="utf-8-sig").splitlines():
        b = after(path)
        if not b.move_stack or b.turn != chess.WHITE:
            raise ValueError(f"Expected a defense with White to move at {path}")
        if len(b.move_stack) == 10:
            p = after(path.rsplit(" ", 1)[0])
            split(p)
            starts[key(p)] = p
        rows[key(b)] = b
    if not rows or not starts:
        raise ValueError("Missing independent defenses")
    table = dict.fromkeys(rows, 0)
    for b in rows.values():
        for move in b.generate_legal_moves():
            b.push(move)
            if not reply(b, table):
                raise ValueError(f"Open independent defense at {b.fen()}")
            b.pop()
    if not all(reply(p, table) for p in starts.values()):
        raise ValueError("Missing initial defense")
    print(len(starts), "defenses from", len(rows), "positions", flush=True)
    return starts.keys()


def paired(path):
    a = after(path)
    b = split(a)
    for x in (a, b):
        if x.is_repetition(2):
            raise ValueError(f"Repeated exit at {path}")
    return a, b


def audit(folder, stem, solved):
    def source(suffix):
        return (folder / (stem + suffix)).read_text(encoding="utf-8-sig").splitlines()

    table, proposed, local = {}, {}, []
    for suffix, allowed in (("-revised.tsv", {"exit"}), ("-circuits.tsv", {"exit"}),
                            ("-links.tsv", {"local", "guard", "helper", "return"})):
        for row in source(suffix):
            side, kind, clock, path = row.split("\t")
            b = after(path)
            k = key(b)
            if side != "White" or kind not in allowed or not path:
                raise ValueError(f"Invalid row in {suffix} at {path}")
            if b.turn != (kind != "return") or b.halfmove_clock != int(clock):
                raise ValueError(f"Wrong turn or clock at {path}")
            if k in table or k in proposed:
                raise ValueError(f"Duplicate key at {path}")
            if kind == "return":
                proposed[k] = b
            else:
                table[k] = 0 if kind == "guard" else int(clock)
                if kind != "exit":
                    b.halfmove_clock = table[k]
                    local.append((kind, b))

    start = chess.Board()
    for first in start.generate_legal_moves():
        start.push(first)
        start.push_uci("e7e5")
        if table.get(key(start), 150) > start.halfmove_clock:
            raise ValueError(f"Missing opening root after {first}")
        start.pop()
        start.pop()
    for b in proposed.values():
        if not reply(b, table):
            raise ValueError(f"Missing return at {b.fen()}")
    positions, left, original = {}, {}, {}
    previous, overlap = 0, 0
    for row in source("-after-threats.tsv"):
        clock, path = row.split("\t")
        prefix, last = path.rsplit(" ", 1)
        if prefix not in positions:
            positions[prefix] = paired(prefix)
        a, b = positions[prefix]
        move = a.push_uci(last)
        k, n = key(a), a.halfmove_clock
        if a.turn != chess.BLACK or k in original or n != int(clock):
            raise ValueError(f"Duplicate key or changed clock at {path}")
        original[k] = n
        if k in proposed:
            if proposed[k].halfmove_clock != n:
                raise ValueError(f"Return at wrong clock at {path}")
            overlap += k in solved
        elif k not in solved:
            b.push_uci(flip(move).uci())
            if key(b) != key(a.mirror()) or b.halfmove_clock != n:
                raise ValueError(f"Wrong reflected request at {path}")
            if a.is_repetition(2) or b.is_repetition(2):
                previous += 1
            b.pop()
            left[k] = row
        a.pop()
    if proposed.keys() - original.keys():
        raise ValueError("Return outside the book")
    for kind, b in local:
        for m in b.generate_legal_moves():
            b.push(m)
            if b.is_checkmate() or (key(b) not in solved and
                    original.get(key(b), 150) > b.halfmove_clock and not reply(b, table)):
                raise ValueError(f"Missing answer from {kind} at {b.fen()}")
            b.pop()
    if previous:
        raise ValueError(f"{previous} repeated requests in {stem}")
    if list(left.values()) != source("-after-returns.tsv"):
        raise ValueError(f"Wrong remaining requests in {stem}")
    singles = 0
    for row in source("-revised.tsv"):
        path = row.rsplit("\t", 1)[1]
        board = after(path)
        count = 0
        for attack in board.generate_legal_moves():
            board.push(attack)
            k = key(board)
            if k in left and original[k] <= board.halfmove_clock:
                count += 1
            board.pop()
        if not count:
            raise ValueError(f"No outstanding attack at {path}")
        singles += count == 1
    print(stem, singles, "exits with one remaining attack")
    print(stem, len(proposed), "returns,", len(original.keys() & solved), "independent,",
          overlap, "overlap,", len(left), "left,", previous, "repeated", flush=True)
    return left.keys()


def main(folder):
    solved = independent(folder / "holds.txt")
    a = audit(folder, "queen", solved)
    b = audit(folder, "queen-material", solved)
    print(len(a & b), "shared,", len(a | b), "distinct remaining requests")


if __name__ == "__main__":
    main(Path(sys.argv[1]))

# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Replay checking defenses and export finite Lean proofs with return leaves."""

from collections import Counter
from pathlib import Path
import sys

import chess

from direct import key
from finish import lean
from lines import flip, split


def moves(words):
    return tuple(map(chess.Move.from_uci, words))


def read(path):
    plans = []
    branches = {}
    line = ()
    for row in path.read_text(encoding="utf-8-sig").splitlines():
        tag, *words = row.split()
        if tag == "start":
            depth, line = int(words[0]), moves(words[1:])
            branches = {}
            if not 1 <= depth <= 5 or len(line) not in (4, 6, 8, 10):
                raise ValueError("Unexpected start or depth")
            plans.append((line, branches, depth))
        elif tag == "live":
            if not plans or "live" in branches:
                raise ValueError("Unexpected witness")
            branches["live"] = moves(words)
        elif tag in ("mate", "back"):
            ms = moves(words)
            if not plans or ms[:len(line)] != line or len(ms) % 2 or len(ms) <= len(line):
                raise ValueError(f"Bad leaf at {row}")
            t = branches
            for a, d in zip(ms[len(line)::2], ms[len(line)+1::2]):
                if "end" in t:
                    raise ValueError("Moves after a leaf")
                reply, t = t.setdefault(a, (d, {}))
                if reply != d:
                    raise ValueError("Inconsistent checks")
            if t:
                raise ValueError("Conflicting leaf")
            t["end"] = tag
        else:
            raise ValueError(f"Unknown record {tag}")
    if not plans:
        raise ValueError("No proposed defenses")
    return plans


def replay(b, tree, past, budget, side, stats, positions):
    if not b.is_check() or budget < 0:
        raise ValueError(f"Missing check or exceeded depth at {b.fen()}")
    here = key(b)
    positions[here] = b.is_checkmate()
    end = tree.get("end")
    if end:
        if end == "back" and here not in past:
            raise ValueError("Return must match a strict ancestor")
        if end == "mate" and not b.is_checkmate():
            raise ValueError("False mate")
        stats[end] += 1
        return
    options = {side(m) for m in tree}
    if not options or options != set(b.legal_moves):
        raise ValueError(f"Missing or illegal escape at {b.fen()}")
    for a, (d, child) in tree.items():
        b.push_uci(side(a).uci())
        b.push_uci(side(d).uci())
        replay(b, child, past | {here}, budget-1, side, stats, positions)
        b.pop()
        b.pop()


def render(tree, pad):
    if "end" in tree:
        return "." + tree["end"]
    cells = []
    for a, (d, child) in tree.items():
        cells.append(f"({lean(a)}, {lean(d)}, {render(child, pad + '  ')})")
    return ".fork [\n" + pad + (",\n" + pad).join(cells) + "]"


def exported(ms):
    return "[" + ", ".join(map(lean, ms)) + "]"


def generate(path, destination):
    text = """import SolveChess.Reflect.Circuit

/-! # Checking circuits from checks/circuit.py -/

namespace SolveChess.Reflect.Split.Develop.Circuit

open Square

set_option Elab.async false
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

"""
    names = []
    direct, reverse = {}, {}
    stats, mirrored = Counter(), Counter()
    for i, (line, tree, n) in enumerate(read(path)):
        witness = tree.pop("live")
        b = chess.Board()
        for m in line:
            b.push_uci(m.uci())
        other = split(b)
        for board, side, totals, region in [(b, lambda m: m, stats, direct),
                                            (other, flip, mirrored, reverse)]:
            if board.is_game_over(claim_draw=True):
                raise ValueError("Already over")
            route = board.copy()
            for m in witness:
                route.push_uci(side(m).uci())
            if not route.is_checkmate():
                raise ValueError("Invalid witness")
            start = totals["back"]
            replay(board, tree, set(), n, side, totals, region)
            if totals["back"] == start:
                raise ValueError("Expected a circuit")
        name = f"plan{i}"
        names.append(name)
        text += f"def {name} : Plan :=\n  ⟨{lean(line[0])}, {exported(line[2:])},\n"
        text += f"   {exported(witness)}, {n}, {render(tree, '     ')}⟩\n\n"
        text += f"private theorem ok{i} : {name}.check = true := by\n"
        text += "  apply (Bool.and_eq_true _ _).mpr\n  constructor <;> as_aux_lemma => decide +kernel\n\n"
    if stats != mirrored or len(direct) != len(reverse) or sum(direct.values()) != sum(reverse.values()):
        raise ValueError("Reflection mismatch")
    rows = [", ".join(names[i:i+8]) for i in range(0, len(names), 8)]
    text += "def plans := [" + ",\n    ".join(rows) + "]\n\n"
    text += "theorem passed : plans.all Plan.check = true := by\n  simp only [plans, List.all_cons, List.all_nil,\n    "
    proofs = [f"ok{i}" for i in range(len(names))]
    text += ",\n    ".join(", ".join(proofs[i:i+10]) for i in range(0, len(names), 10))
    text += ", Bool.and_self]\n\nend SolveChess.Reflect.Split.Develop.Circuit\n"
    destination.write_text(text, encoding="utf-8", newline="\n")
    print(f"{len(names)} plans, {len(direct)} keys, {sum(direct.values())} mated, "
          f"{stats['mate']} mate leaves, {stats['back']} returns per color")


if __name__ == "__main__":
    generate(*map(Path, sys.argv[1:]))

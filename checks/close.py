# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Rebuild an opening after closing some attacks with full-game defenses."""

import csv
import re
from collections import Counter
from pathlib import Path
import sys

import chess

from counter import add_nodes
from direct import key
from finish import check, lean, moves, render
from replies import insert


def load(path):
    home, exits = {}, {}
    with path.open(encoding="utf-8-sig", newline="") as f:
        for side, kind, clock, text in csv.reader(f, delimiter="\t"):
            board = chess.Board()
            for m in text.split():
                board.push_uci(m)
            if side != "White" or kind not in ("home", "exit") or board.halfmove_clock != int(clock):
                raise ValueError(f"Unexpected opening row at {text}")
            insert(home if kind == "home" else exits, board, tuple(board.move_stack))
    return home, exits


def block(i, row):
    line, n, tree = row
    first, jump, *tail = line
    if jump.uci() != "e7e5" or len(line) not in (4, 6, 8, 10, 12):
        raise ValueError(f"Bad prefix in guard {i}")
    hints = list(dict.fromkeys(moves(tree)))
    return (f"def plan{i} : Case :=\n  ⟨" + lean(first) + ", [" + ", ".join(map(lean, tail))
            + "], " + str(n) + ",\n   [" + ", ".join(map(lean, hints))
            + "], " + render(tree, "     ") + "⟩\n")


def replay(tree, pad):
    """Bound each kernel reduction by splitting wide decisions."""
    if sum(1 for _ in moves(tree)) <= 8:
        return pad + "as_aux_lemma => decide +kernel\n"
    text = pad + "apply fork\n" + pad + "· as_aux_lemma => decide +kernel\n"
    for reply, child in tree.values():
        text += pad + "apply cons\n" + pad + "· as_aux_lemma => decide +kernel\n"
        text += pad + "· " + replay(child, pad + "  ").lstrip()
    return text + pad + "rfl\n"


def export(certificates, path, namespace="Guard", generator="close.py"):
    # Reuse a proof only when all five generated fields match. Preserve
    # the row order because the player uses it to break ties.
    shared = {}
    if namespace == "Guard":
        data = Path(__file__).resolve().parents[1] / "SolveChess/Reflect/FinishData.lean"
        for j, case in re.findall(r"def exit(\d+) : Case where\n(.*?)\n\n",
                                  data.read_text(encoding="utf-8"), re.S):
            fields = re.split(r"\n(?=  \w+ := )", case)
            key = ",".join(x.split(" := ", 1)[1] for x in fields)
            shared["".join(key.split())] = int(j)
    dep = "FinishProof" if shared else "Finish"
    text = f"""import SolveChess.Reflect.{dep}

/-! # Branches exported by checks/{generator} -/

namespace SolveChess.Reflect.Split.Develop.Finish.{namespace}

open Square

set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 36000

"""
    batches = []
    reused = {}
    for start in range(0, len(certificates), 12):
        end = min(start + 12, len(certificates))
        for i in range(start, end):
            item = block(i, certificates[i])
            key = item.split("⟨", 1)[1].rstrip()[:-1]
            j = shared.get("".join(key.split()))
            if j is not None:
                reused[i] = j
                item = f"def plan{i} : Case := exit{j}\n"
            text += item + "\n"
        name = f"group{len(batches)}"
        batches.append(name)
        text += f"def {name} := [" + ", ".join(f"plan{i}" for i in range(start, end)) + "]\n\n"
        text += f"private theorem {name}_ok : {name}.all Case.check = true := by\n"
        singles = 0
        for i in range(start, end + 1):
            if i < end and i not in reused and sum(1 for _ in moves(certificates[i][2])) <= 8:
                singles += 1
                continue
            if singles:
                text += f"  iterate {singles}\n    apply one\n    · as_aux_lemma => decide +kernel\n"
                singles = 0
            if i in reused:
                text += ("  apply one (List.all_eq_true.mp Finish.passed _ "
                         f"(List.getElem_mem (l := cases) (n := {reused[i]}) (by decide)))\n")
            elif i < end:
                text += "  apply one\n  · refine (Bool.and_eq_true _ _).mpr ⟨?_, ?_⟩\n"
                text += "    · as_aux_lemma => decide +kernel\n"
                text += replay(certificates[i][2], "    ")
        text += "  rfl\n\n"
    text += "def plans := [" + ", ".join(batches) + "].flatten\n\n"
    text += "theorem passed : plans.all Case.check = true := by\n"
    text += "  simp only [plans, List.flatten_cons, List.flatten_nil, List.all_append,\n"
    text += "    " + ", ".join(name + "_ok" for name in batches) + ", List.all_nil, Bool.and_self]\n\n"
    text += f"end SolveChess.Reflect.Split.Develop.Finish.{namespace}\n"
    path.write_text(text, encoding="utf-8", newline="\n")


def register(path, lean_path, namespace="Guard", generator="close.py", known=frozenset()):
    """Independently find an answer for every legal escape at every new node."""
    certificates = []
    seen, closed, depths = set(), {}, Counter()
    for text in path.read_text(encoding="utf-8-sig").splitlines():
        board = chess.Board()
        for m in text.split():
            board.push_uci(m)
        k = key(board)
        if k in seen:
            continue
        seen.add(k)
        for n in range(1, 7):
            tree = check(board, n)
            if tree is not None:
                break
        else:
            raise ValueError(f"No checking continuation after {text}")
        line = tuple(board.move_stack)
        add_nodes(closed, board, line, tree)
        board.push(tree[0])
        if key(board) not in known:
            certificates.append((line + (tree[0],), n - 1, tree[1]))
        board.pop()
        depths[n] += 1
    print(f"{len(seen)} distinct attacks, {len(closed)} protected positions, "
          f"mate depths {sorted(depths.items())}", file=sys.stderr)
    if lean_path:
        export(certificates, lean_path, namespace, generator)
        print(f"Exported {len(certificates)} plans", file=sys.stderr)
    return closed


def prune(home, exits, closed):
    """Keep only reachable internal rows and reuse an exit whenever possible."""
    pending = [k for k, (_, line) in home.items() if len(line) == 2]
    keep = {}
    leaves = {}
    choices = set()
    while pending:
        src = pending.pop()
        if src in keep or src in closed:
            continue
        board, line = keep[src] = home[src]
        for a in board.generate_legal_moves():
            board.push(a)
            attack = key(board), len(line), board.halfmove_clock
            if attack not in choices:
                back, out = [], []
                for d in board.generate_legal_moves():
                    board.push(d)
                    dest = key(board)
                    if dest in closed:
                        board.pop()
                        break
                    if dest in home:
                        b, path = home[dest]
                        if b.halfmove_clock <= board.halfmove_clock and len(path) <= len(line) + 2:
                            back.append(dest)
                    if len(line) == 6 and dest in exits and exits[dest][0].halfmove_clock <= board.halfmove_clock:
                        out.append(dest)
                    board.pop()
                else:
                    if back:
                        pending.append(min(back, key=lambda k: (k not in keep, len(home[k][1]))))
                    elif out:
                        dest = next((k for k in out if k in leaves), out[0])
                        leaves[dest] = exits[dest]
                    else:
                        raise ValueError(f"No reply to {a} at {board.fen()}")
                choices.add(attack)
            board.pop()
    return keep, leaves


def write(home, exits, closed):
    print(f"{len(home)} original rows kept, {len(exits)} remaining exits", file=sys.stderr)
    out = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    for kind, table in [("home", home), ("guard", closed), ("exit", exits)]:
        for board, line in table.values():
            out.writerow(["White", kind, board.halfmove_clock, " ".join(m.uci() for m in line)])


if __name__ == "__main__":
    home, exits = load(Path(sys.argv[1]))
    closed = register(Path(sys.argv[2]), Path(sys.argv[3]) if len(sys.argv) == 4 else None)
    keep, leaves = prune(home, exits, closed)
    mates = sum(board.is_checkmate() for board, _ in closed.values())
    covered = exits.keys() & closed.keys()
    bypassed = exits.keys() - leaves.keys() - covered
    print(f"{mates} mates and {len(closed) - mates} live positions, "
          f"{len(covered)} original exits solved and {len(bypassed)} bypassed", file=sys.stderr)
    write(keep, leaves, closed)

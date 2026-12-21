# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Verify one defensive reply to every affordable attack, then split the Lean proof."""

from pathlib import Path
import sys

from finish import lean, render
from guided import build
from overlap import after
from threats import collection


def read(b, n, budget, tokens):
    count = int(next(tokens))
    if not n:
        if count:
            raise ValueError("Tree extends beyond the last turn")
        return {}
    moves = {m.uci() for m in b.legal_moves if budget or b.gives_check(m)}
    if count != len(moves):
        raise ValueError(f"Wrong branch count at {b.fen()}")
    tree = {}
    while moves:
        word = next(tokens)
        if word not in moves:
            raise ValueError(f"Unexpected move {word} at {b.fen()}")
        moves.remove(word)
        attack = b.push_uci(word)
        left = budget - int(not b.is_check())
        reply = b.parse_uci(next(tokens))
        if not b.is_legal(reply):
            raise ValueError(f"Illegal reply {reply} at {b.fen()}")
        b.push(reply)
        tree[attack] = reply, read(b, n - 1, left, tokens)
        b.pop()
        b.pop()
    return tree


def size(tree):
    return sum(1 + size(t) for _, t in tree.values())


def square_list(moves):
    return "[" + ", ".join(map(lean, moves)) + "]"


HEADER = """
namespace SolveChess.Reflect.Split.Develop.Allowance.Example

open Square Block

set_option Elab.async false
set_option maxRecDepth 36000
set_option maxHeartbeats 120000000
"""
END = "\nend SolveChess.Reflect.Split.Develop.Allowance.Example\n"


def export(folder, row, file, turns, allowance, prefix):
    b = after(row.split("\t")[1])
    tokens = iter(file.read_text(encoding="utf-8-sig").split())
    tree = read(b, turns, allowance, tokens)
    if next(tokens, None) is not None:
        raise ValueError("Unused certificate data")
    if prefix == "Replay":
        print(f"Verified {size(tree)} defensive replies")
        return
    tasks, proofs = [], []
    root = f"(endOf {square_list(b.move_stack)}).position"

    def solve(position, n, budget, node):
        arms, batch = [], {}

        def emit():
            if not batch:
                return
            name = f"{prefix}Part{len(tasks)}"
            contents = render(batch, "    ").replace(".mate", ".fork []").removeprefix(".fork ")
            tasks.append(f"""
theorem {name} : Handles {n - 1} {budget} {position} {square_list(batch)} :=
  batch {contents} (by decide +kernel)
""")
            arms.append(name)
            batch.clear()

        for a, (d, child) in node.items():
            if size(batch) + size(child) + 1 > 12:
                emit()
            if size(child) + 1 <= 12:
                batch[a] = d, child
                continue
            left = budget - int(not b.gives_check(a))
            next_pos = f"(applyMove (applyMove {position} {lean(a)}) {lean(d)})"
            b.push(a)
            b.push(d)
            sub = solve(next_pos, n - 1, left, child)
            b.pop()
            b.pop()
            # The child theorem uses the inferred budget only after the
            # kernel checks the reply and subtraction in this branch.
            name = f"{prefix}Branch{len(proofs)}"
            proofs.append(f"""
theorem {name} : Handles {n - 1} {budget} {position} [{lean(a)}] :=
  single (d := {lean(d)}) (left := {left}) (by decide +kernel) {sub}
""")
            arms.append(name)

        emit()
        total = arms[-1]
        for arm in reversed(arms[:-1]):
            total = f"(join {arm} {total})"
        name = f"{prefix}Node{len(proofs)}"
        proofs.append(f"""
theorem {name} : Survive {n} {budget} {position} :=
  complete (by decide +kernel) {total}
""")
        return name

    last = solve(root, turns, allowance, tree)
    imports = []
    for i in range(0, len(tasks), 12):
        part = f"{prefix}{len(imports)}"
        imports.append(f"import {part}\n")
        text = "import SolveChess.Reflect.Allowance\n" + HEADER + "".join(tasks[i:i+12]) + END
        (folder / f"{part}.lean").write_text(text, encoding="utf-8", newline="\n")
    goal = f"\ntheorem {prefix}Safe : Survive {turns} {allowance} {root} := {last}\n"
    text = "".join(imports) + HEADER + "".join(proofs) + goal + END
    (folder / f"{prefix}All.lean").write_text(text, encoding="utf-8", newline="\n")
    print(f"{size(tree)} replies in {len(tasks)} batches across {len(imports)} modules")


def wins(folder, source, quick, slow):
    fast = build(source, Path("checks/allowance_fast.txt"), quick, folder, allowance=3)
    count = build(source, Path("checks/allowance_once.txt"), slow, folder, offset=fast, allowance=1)
    if fast != 1 or count != 5:
        raise ValueError("Missing attack")
    (folder / "Collection.lean").write_text(collection([], range(1, 6)), encoding="utf-8", newline="\n")


if __name__ == "__main__" and sys.argv[1] == "wins":
    wins(*map(Path, sys.argv[2:]))
elif __name__ == "__main__":
    folder, source, certificate, turns, budget, prefix = sys.argv[1:]
    out = Path(folder)
    out.mkdir(parents=True, exist_ok=True)
    row, = Path(source).read_text(encoding="utf-8-sig").splitlines()
    export(out, row, Path(certificate), int(turns), int(budget), prefix)

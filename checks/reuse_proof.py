# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Generate an independent kernel proof for each closed opening defense."""

from collections import Counter
from pathlib import Path
import sys

from close import export as export_tree
from escape import reflected
from lines import split
from quiet import verify
from loop_batch import line, move
from loop_export import code, edges, proof, tree
from overlap import after


def emit(case, clock, path, witness, paths):
    b = after(path)
    choices = {}
    for branch in paths:
        q = b.copy(stack=False)
        for word in branch:
            m = q.parse_uci(word)
            if not q.turn:
                choices.setdefault(code(q), m)
            q.push(m)
    graph = edges(b, choices, b.turn)
    a, _, *tail = path.split()
    return len(graph), f"""import SolveChess.Reflect.ReplayParts

namespace SolveChess.ReuseProof.Case{case}

open Replay Square Reflect.Split

set_option maxRecDepth 36000
set_option maxHeartbeats 100000000
set_option Elab.async false

def site : Part.Site :=
  ⟨4, {move(a)},
    {line(tail)},
    {clock},
    {line(witness)}⟩

def graph : Part where
  rows := {tree(sorted(graph))}
  needs := .leaf

theorem tested : Part.check .white graph = true := by
  unfold Part.check graph
  {proof(len(graph))}

theorem linked : Part.links [graph] = true := by decide +kernel
theorem reached : Part.Site.check [graph] site = true := by decide +kernel

theorem defended :
    ReachableState (endOf site.direct) ∧ ReachableState (endOf site.other) ∧
    ∀ n history,
      ForcesAtLeastDraw .black (Part.black [graph]) ⟨(endOf site.direct).position,n,history⟩ ∧
      ForcesAtLeastDraw .white (Part.white [graph]) ⟨(endOf site.other).position,n,history⟩ := by
  exact (Part.both (by simpa using tested) linked reached).2

end SolveChess.ReuseProof.Case{case}
"""


def win(folder, index, path, branches, quiet=1):
    """If no branch returns to an ancestor, try to certify a forced win."""
    tree = {}
    first = branches[0][0]
    root = after(path)
    root.push_uci(first)
    for opening, *tail in branches:
        if first != opening or len(tail) % 2:
            raise ValueError("Inconsistent defense")
        b = root.copy(stack=False)
        node = tree
        for a, d in zip(tail[::2], tail[1::2]):
            attack = b.push_uci(a)
            reply = b.push_uci(d)
            choice, node = node.setdefault(attack, (reply, {}))
            if choice != reply:
                raise ValueError("Inconsistent reply")
        if not b.is_checkmate():
            return None

    other = split(root)
    depth = verify(root, tree, quiet)
    if verify(other, reflected(tree), quiet) != depth:
        raise ValueError("Different deadlines")
    name = f"ReuseWin{index}"
    file = folder / f"Win{index}.lean"
    export_tree([(root.move_stack, depth, tree)], file, name, "reuse_proof.py")
    text = file.read_text(encoding="utf-8")
    ns = f"SolveChess.Reflect.Split.Develop.Finish.{name}"
    text = "import SolveChess.Reflect.Responses\n" + text
    text += f"""
namespace {ns}

theorem win :
    Guard.Starts plan0.direct .black (Ranked.black [plan0]) {2*depth} ∧
    Guard.Starts plan0.split .white (Ranked.white [plan0]) {2*depth} :=
  Responses.win (x := plan0) (List.all_eq_true.mp passed _ (by simp [plans, group0]))

end {ns}
"""
    file.write_text(text, encoding="utf-8", newline="\n")
    return 2*depth + 1


def export(source, plan, folder, quiet=1):
    folder.mkdir(exist_ok=True, parents=True)
    rows = source.read_text(encoding="utf-8-sig").splitlines()
    starts = {}
    for hint in plan.read_text(encoding="utf-8-sig").splitlines():
        tag, token, *tail = hint.split()
        if tag == "hold":
            row = rows[int(token)]
            starts[row] = (tail, [])
        if tag == "line":
            starts[row][1].append([token, *tail])
    sizes = []
    wins = Counter()
    for i, row in enumerate(sorted(starts)):
        clock, path = row.split("\t")
        n, text = emit(i, clock, path, *starts[row])
        sizes.append(n)
        limit = win(folder, sum(wins.values()), path, starts[row][1], quiet)
        if limit is not None:
            wins[limit] += 1
        (folder / f"Pair{i}.lean").write_text(text, encoding="utf-8", newline="\n")
    print(f"Mate deadlines in plies {sorted(wins.items())}")
    print(f"Exported {len(starts)} pairs, largest graph {max(sizes)} keys")
    return len(starts), sum(wins.values())


if __name__ == "__main__":
    export(*map(Path, sys.argv[1:]))

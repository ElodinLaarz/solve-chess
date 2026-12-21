# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Build paired proofs of mating replies after the fifth attack."""

from collections import Counter
from pathlib import Path
import re
import sys

import chess

from close import export
from direct import key
from finish import lean, moves
from lines import flip, split
from quiet import read, verify


def reflected(tree):
    return {flip(a): (flip(d), reflected(child)) for a, (d, child) in tree.items()}


def sole(singles, path, family="Sole", scope="", generator="escape.py"):
    export([case for _, _, xs in singles for case in xs], path, namespace=family, generator=generator)
    text = "import SolveChess.Reflect.Escape\n" + path.read_text(encoding="utf-8")
    text += f"""
namespace SolveChess.Reflect.Split.Develop.Escape{scope}

open Square Finish.{family}

set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 36000

def choices : List Choice := [
"""
    index = 0
    rows = []
    for line, keep, cases in singles:
        first, _, *tail = line
        answers = ", ".join(f"plan{i}" for i in range(index, index + len(cases)))
        index += len(cases)
        moves_text = ", ".join(map(lean, tail))
        rows.append(f"  ⟨{lean(first)}, [{moves_text}],\n   {lean(keep)}, [{answers}]⟩")
    text += ",\n".join(rows) + "]\n\n"
    text += f"""theorem checked : choices.all Choice.check = true := by
  iterate {len(rows)}
    apply Escape.cons
    · as_aux_lemma => decide +kernel
  rfl

theorem both {{x : Choice}} (mem : x ∈ choices) :
    Result .white x.direct x.keep ∧ Result .black x.split (move x.keep) := by
  refine pair (List.all_eq_true.mp checked x mem) ?_
  apply List.all_eq_true.mpr
  intro y h
  have all : choices.flatMap Choice.answers = Finish.{family}.plans := rfl
  apply List.all_eq_true.mp Finish.{family}.passed
  rw [← all]
  exact List.mem_flatMap.mpr ⟨x, mem, h⟩

end SolveChess.Reflect.Split.Develop.Escape{scope}
"""
    path.write_text(text, encoding="utf-8", newline="\n")


def generate(folder):
    groups = read(folder / "escape.txt")
    cases = []
    singles = []
    for line in sorted(groups, key=lambda ms: [m.uci() for m in ms]):
        tree = groups[line]
        b = chess.Board()
        for a in line:
            b.push_uci(a.uci())
        other = split(b)
        left = set(b.legal_moves) - tree.keys()
        if not left:
            raise ValueError("Found a completely solved exit")
        solo = len(left) == 1
        start = len(cases)
        for a, (d, child) in sorted(tree.items(), key=lambda pair: pair[0].uci()):
            full = (*line, a, d)
            b.push_uci(a.uci())
            other.push_uci(flip(a).uci())
            if b.is_game_over(claim_draw=True) or other.is_game_over(claim_draw=True):
                raise ValueError("Cannot play a counterattack")
            b.push_uci(d.uci())
            other.push_uci(flip(d).uci())
            if not b.is_check() or key(b.mirror()) != key(other) or b.halfmove_clock != other.halfmove_clock:
                raise ValueError("Mismatched checking replies")
            n = verify(b, child, 0)
            if n > 5 or n != verify(other, reflected(child), 0):
                raise ValueError("Invalid paired deadline")
            cases.append((full, n, child))
            b.pop()
            b.pop()
            other.pop()
            other.pop()
        if solo:
            singles.append((line, left.pop(), cases[start:]))
    print(len(cases), "checked counterattacks", len(singles), "single choices")
    print(Counter(n+1 for _,n,_ in cases), "moves", sum(1 + len(list(moves(t))) for _, _, t in cases))
    dest = folder / "escape-proof"
    dest.mkdir(exist_ok=True)
    for shard in dest.glob("*.lean"):
        if re.fullmatch(r"(?:Batch)[0-9]+\.lean", shard.name):
            shard.unlink()
    for i in range(0, len(cases), 36):
        k = i // 36
        export(cases[i:i + 36], dest / f"Batch{k}.lean", namespace=f"Batch{k}", generator="escape.py")
    sole(singles, folder / "EscapeData.lean")


if __name__ == "__main__":
    generate(Path(sys.argv[1]))

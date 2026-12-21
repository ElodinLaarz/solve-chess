"""Replay each cyclic defense on both histories and export one kernel example."""

from collections import Counter
from pathlib import Path
import subprocess
import sys

import chess

from close import replay as prove
from direct import key
from finish import lean
from lines import flip, split
from overlap import after

# In guide order. Search depth limits the certificate, never the game.
limits = [
    (12, 0), (12, 0), (10, 1), (12, 0), (11, 2), (11, 2), (12, 0), (11, 2),
    (11, 2), (11, 2), (12, 3), (11, 2), (11, 2), (11, 2), (11, 2), (12, 0),
]


def replay(board, tokens, budget, ancestors, mirror=False, export=False):
    tag = next(tokens)
    k = key(board)
    if tag == "back":
        if k not in ancestors:
            raise ValueError("Return to an unknown position")
        return ".back", {}
    attacks = {m for m in board.legal_moves if budget or board.gives_check(m)}
    if int(tag) != len(attacks):
        raise ValueError(f"Wrong attack count at {board.fen()}")
    arms, tree = [], {}
    while attacks:
        a, d = (chess.Move.from_uci(next(tokens)) for _ in range(2))
        if mirror:
            a, d = flip(a), flip(d)
        if a not in attacks:
            raise ValueError("Illegal or duplicate attack")
        attacks.remove(a)
        board.push(a)
        left = budget - int(not board.is_check())
        if not board.is_legal(d):
            raise ValueError("No legal answer")
        board.push(d)
        subtree = replay(board, tokens, left, (*ancestors, k), mirror, export)
        board.pop()
        board.pop()
        if export:
            subtree, child = subtree
            tree[a] = d, child
            arms.append(f"({lean(a)}, {lean(d)}, {subtree})")
    if export:
        return ".fork [" + ",\n".join(arms) + "]", tree


def check(board, words, budget, **options):
    tokens = iter(words)
    proof = replay(board, tokens, budget, (), **options)
    if next(tokens, None) is not None:
        raise ValueError("Unused moves")
    return proof


def export_proof(folder, proof):
    term, tree = proof
    text = f"""import SolveChess.Reflect.AllowanceLoop
import Win1

namespace SolveChess.Reflect.Split.Develop.Allowance.Example

open Square Finish.ReuseWin1
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 36000
def escape : Loop :=
  {term}

open Parts in
theorem passedLoop : test 13 [] 0 (endOf plan0.direct.dropLast).position escape = true := by
{prove(tree, "  ").rstrip()}

end SolveChess.Reflect.Split.Develop.Allowance.Example
"""
    (folder / "Avoid.lean").write_text(text, encoding="utf-8", newline="\n")


def audit(folder, search, checker):
    rows = (folder / "roots.tsv").read_text(encoding="utf-8-sig").splitlines()
    counts = Counter()
    for i, (row, (depth, budget)) in enumerate(zip(rows, limits, strict=True)):
        start = folder / f"start{i}.tsv"
        start.write_text(row + "\n", encoding="utf-8")
        plan = folder / f"proof{i}.txt"
        args = [str(depth), str(budget)]
        with plan.open("wb") as stream:
            subprocess.run([search, start, *args, "--loop"], check=True, stdout=stream)
        subprocess.run([checker, "--loop", start, plan, *args], check=True)
        b = after(row.split("\t")[1])
        words = plan.read_text().split()
        proof = check(b, words, budget, export=i == 1)
        check(split(b), words, budget, mirror=True)
        if i == 1:
            export_proof(folder, proof)
        counts[budget + 1, "pairs"] += 1
        counts[budget + 1, "replies"] += len(words) // 3
        counts[budget + 1, "returns"] += words.count("back")
    for k in sorted({k for k, _ in counts}):
        print(f"Lower bound {k}, pairs {counts[k, 'pairs']}, "
              f"{counts[k, 'replies']} replies, {counts[k, 'returns']} returns")


if __name__ == "__main__":
    audit(Path(sys.argv[1]), *sys.argv[2:])

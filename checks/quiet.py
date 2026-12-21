# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Reconstruct the proposed trees and check each move and leaf independently."""

from pathlib import Path
import subprocess
import sys

import chess

from close import export, replay
from finish import lean, moves, render
from lines import split


def verify(board, tree, allowance):
    if not tree:
        if not board.is_checkmate():
            raise ValueError(f"Unfinished line at {board.fen()}")
        return 0
    if tree.keys() != set(board.legal_moves) or board.is_game_over(claim_draw=True):
        raise ValueError(f"Invalid escape list or premature draw at {board.fen()}")
    depths = []
    for escape, (reply, child) in tree.items():
        board.push(escape)
        if not board.is_legal(reply) or board.is_game_over(claim_draw=True):
            raise ValueError(f"Cannot play {reply} at {board.fen()}")
        board.push(reply)
        left = allowance - (not board.is_check())
        if left < 0:
            raise ValueError(f"Too many non-checks at {board.fen()}")
        depths.append(verify(board, child, left))
        board.pop()
        board.pop()
    return 1 + max(depths)


def read(path):
    roots = {}
    for row in path.read_text(encoding="utf-8-sig").splitlines():
        line = tuple(map(chess.Move.from_uci, row.split()))
        if len(line) < 10 or len(line) % 2:
            raise ValueError(f"Expected an opening and complete pairs at {row}")
        tree = roots.setdefault(line[:8], {})
        for a, d in zip(line[8:-2:2], line[9:-2:2]):
            reply, tree = tree[a]
            if d != reply:
                raise ValueError(f"Inconsistent reply at {row}")
        a, d = line[-2:]
        if a in tree:
            raise ValueError(f"Duplicate branch at {row}")
        tree[a] = d, {}
    if not roots:
        raise ValueError("No proposed continuations")
    return roots


def refutation(board, n, tokens):
    if not n:
        return {}
    checks = {m for m in board.legal_moves if board.gives_check(m)}
    tree = {}
    while checks:
        a = next(tokens)
        if a not in checks:
            raise ValueError(f"Unexpected check {a} at {board.fen()}")
        checks.remove(a)
        board.push(a)
        d = next(tokens)
        board.push_uci(d.uci())
        tree[a] = d, refutation(board, n - 1, tokens)
        board.pop()
        board.pop()
    return tree


def defenses(cases, exe, path):
    requests = "".join(f"{n} " + " ".join(m.uci() for m in line) + "\n" for line, n, _ in cases)
    result = subprocess.check_output([exe], input=requests, text=True)
    text = """import SolveChess.Reflect.Block
import SolveChess.Reflect.QuietData

/-! # Defenses against continuous checks exported by checks/quiet.py -/

namespace SolveChess.Reflect.Split.Develop.Block

open Square Finish.Quiet

set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 36000

"""
    for i, ((line, n, _), row) in enumerate(zip(cases, result.splitlines(), strict=True)):
        b = chess.Board()
        tokens = map(chess.Move.from_uci, row.split())
        escape = next(tokens)
        for m in (*line, escape):
            b.push_uci(m.uci())
        tree = refutation(b, n, tokens)
        if next(tokens, None) is not None:
            raise ValueError("Unused defensive moves")
        print(f"After {escape}, {sum(1 for _ in moves(tree))} checks answered")
        body = render(tree, "  ").replace(".mate", ".fork []")
        text += f"def defense{i} : Tree := {body}\n\n"
        text += f"theorem needed{i} : Needed plan{i} := by\n"
        text += f"  apply both (t := defense{i}) (a := {lean(escape)})\n"
        text += "  · as_aux_lemma => decide +kernel\n" * 2
        text += replay(tree, "  ") + "\n"
    text += "end SolveChess.Reflect.Split.Develop.Block\n"
    path.write_text(text, encoding="utf-8", newline="\n")


def generate(path, output, exe, blocks):
    cases = []
    for line, tree in read(path).items():
        b = chess.Board()
        for m in line:
            b.push_uci(m.uci())
        split(b)
        depth = verify(b, tree, 1)
        print(f"{b.fen()} depth {depth}, {sum(1 for _ in moves(tree))} replies")
        cases.append((line, depth, tree))
    export(cases, output, namespace="Quiet", generator="quiet.py")
    defenses(cases, exe, blocks)


if __name__ == "__main__":
    generate(*map(Path, sys.argv[1:]))

# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Rediscover and export the checking trees that close e-file exits."""

from pathlib import Path
import sys

import chess

from rush import exits


def check(board, n):
    """Choose a checking reply. The opponent can play any legal move."""
    if not n:
        return None
    best = None
    size = None
    for move in board.generate_legal_moves():
        if not board.gives_check(move):
            continue
        board.push(move)
        child = defend(board, n - 1)
        board.pop()
        if child is not None:
            count = sum(1 for _ in moves(child))
            if size is None or count < size:
                best, size = (move, child), count
            if count == 0:
                break
    return best


def defend(board, n):
    tree = {}
    for attack in board.generate_legal_moves():
        board.push(attack)
        branch = check(board, n)
        board.pop()
        if branch is None:
            return None
        tree[attack] = branch
    if tree or board.is_check():
        return tree
    return None


def moves(tree):
    for reply, child in tree.values():
        yield reply
        yield from moves(child)


def lean(move):
    uci = move.uci()
    choice = "some ." + chess.piece_name(move.promotion) if move.promotion else "none"
    return "⟨" + uci[:2] + "," + uci[2:4] + "," + choice + "⟩"


def render(tree, pad):
    if not tree:
        return ".mate"
    cells = []
    for a, (d, child) in tree.items():
        cells.append("(" + lean(a) + ", " + lean(d) + ", " + render(child, pad + "  ") + ")")
    return ".fork [\n" + pad + (",\n" + pad).join(cells) + "]"


def export(boards):
    print("""import SolveChess.Reflect.Finish

/-! # Counterattacks exported by checks/finish.py -/

namespace SolveChess.Reflect.Split.Develop.Finish

open Square
""")
    names = []
    for index, board in enumerate(boards):
        first, jump, *tail = board.move_stack
        if jump.uci() != "e7e5" or len(tail) != 6:
            raise ValueError("Not an e-file exit")
        for depth in range(9):
            tree = defend(board, depth)
            if tree is not None:
                break
        else:
            raise ValueError(f"No forced checkmate at {board.fen()}")
        name = f"exit{index}"
        names.append(name)
        hints = list(dict.fromkeys(moves(tree)))
        print(f"def {name} : Case where")
        print("  first := " + lean(first))
        print("  tail := [" + ", ".join(map(lean, tail)) + "]")
        print("  depth := " + str(depth))
        print("  hints := [" + ", ".join(map(lean, hints)) + "]")
        print("  tree := " + render(tree, "    ") + "\n")
    print("def cases : List Case := [" + ", ".join(names) + "]\n")
    print("end SolveChess.Reflect.Split.Develop.Finish")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    with Path(sys.argv[1]).open(encoding="utf-8-sig") as stream:
        export(exits(stream))

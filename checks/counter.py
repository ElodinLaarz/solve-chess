# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Replace the fourth reply wherever a short queen attack forces mate."""

import argparse
from collections import Counter
import csv
from pathlib import Path
import sys

import chess

from direct import key
from replies import insert
from split import defend


# These are candidate moves for Black only. Every White escape must lose.
PLANS = [
    (1, "d8h4"),
    (3, "d8a5 a5b4"),
    (3, "d8b6 b6b4"),
    (3, "d8h4 h4g3"),
    (5, "d8a5 a5b4 a5b5 b5b4 a5c5 f8d6"),
    (5, "d8a5 a5b4 a5c5 b8d7"),
    (5, "d8a5 a5b4 a5c5 f8d6"),
]
HINTS = [(depth, [chess.Move.from_uci(m) for m in text.split()])
         for depth, text in PLANS]


def mate(board, moves, depth):
    """Return the move tree, or None if any legal defense escapes."""
    for move in moves:
        if not board.is_legal(move) or not board.gives_check(move):
            continue
        board.push(move)
        replies = {}
        for reply in board.generate_legal_moves():
            if depth == 1:
                break
            board.push(reply)
            tail = mate(board, moves, depth - 2)
            board.pop()
            if tail is None:
                break
            replies[reply] = tail
        else:
            board.pop()
            return move, replies
        board.pop()
    return None


def find(board):
    # Prefer the shorter lists of moves at equal depth.
    for i in (0, 1, 2, 3, 5, 6, 4):
        depth, hints = HINTS[i]
        if not board.is_legal(hints[0]) or not board.gives_check(hints[0]):
            continue
        tree = mate(board, hints, depth)
        if tree:
            return i, tree
    return None


def add_nodes(table, board, line, tree):
    """A terminal position has no legal attack, so it closes a table row."""
    move, replies = tree
    board.push(move)
    insert(table, board, line + (move,))
    for reply, subtree in replies.items():
        board.push(reply)
        add_nodes(table, board, line + (move, reply), subtree)
        board.pop()
    board.pop()


def load(path):
    home, attacks, old = {}, {}, set()
    with path.open(encoding="utf-8-sig", newline="") as source:
        for side, kind, clock, text in csv.reader(source, delimiter="\t"):
            board = chess.Board()
            for m in text.split():
                board.push_uci(m)
            if side != "White" or board.halfmove_clock != int(clock):
                raise ValueError(f"Bad input after {text}")
            if kind == "exit":
                old.add(key(board))
                continue
            if kind != "home":
                raise ValueError(f"Unknown row type {kind}")
            line = tuple(board.move_stack)
            insert(home, board, line)
            if len(line) == 6:
                for move in board.generate_legal_moves():
                    board.push(move)
                    insert(attacks, board, line + (move,))
                    board.pop()
    return home, attacks, old


def explore(path):
    home, attacks, old = load(path)
    leaves, closed, matches = {}, {}, []
    for board, line in attacks.values():
        found = find(board)
        if found:
            index, tree = found
            matches.append((index, " ".join(m.uci() for m in line)))
            add_nodes(closed, board, line, tree)
            continue
        reply = defend(board)
        board.push(reply)
        insert(leaves, board, line + (reply,))
    print(f"{len(attacks)} attacks, {len(closed)} closed rows, {len(leaves)} open rows, "
          f"{len(old - leaves.keys())} old keys removed, {len(leaves.keys()-old)} new keys",
          file=sys.stderr)
    print("Wins by plies", sorted(Counter(PLANS[i][0] for i, _ in matches).items()), file=sys.stderr)
    if (len(attacks), len(matches), len(closed), len(leaves)) != (34666, 289, 499, 30435):
        raise ValueError("Unexpected number of attacks, counterattacks or table rows")
    if closed.keys() & (home.keys() | leaves.keys()):
        raise ValueError("Overlapping rows")
    home.update(closed)
    return home, leaves, sorted(matches)


def certificate(matches):
    """Reproduce the moves and batches in QueenData.lean."""
    lines = []
    for i, (plies, text) in enumerate(PLANS):
        moves = [f"⟨{m[:2]}, {m[2:]}, none⟩" for m in text.split()]
        chunks = [", ".join(moves[j:j+4]) for j in range(0, len(moves), 4)]
        hints = ",\n   ".join(chunks)
        lines.append(f"private def line{i} := row {plies} [{hints}]")

    rows = []
    for i, text in matches:
        ms = text.split()
        if ms[1::2] != ["d7d5", "c7c6", "e7e6"]:
            raise ValueError(f"Unexpected move order after {text}")
        squares = " ".join(f"{m[:2]} {m[2:]}" for m in ms[::2])
        rows.append(f"  line{i} {squares}")
    groups = ["[\n" + ",\n".join(rows[i:i+2]) + "]" for i in range(0, len(rows), 2)]
    lines.extend(["", "/-- Batches keep each reduction within the kernel memory limit. -/",
                  "def groups : List (List Case) := [", ",\n".join(groups) + "]"])
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="TSV exported by checks/split.py")
    parser.add_argument("--lean", action="store_true", help="write the Lean data instead of TSV")
    args = parser.parse_args()
    home, leaves, matches = explore(args.source)
    block = certificate(matches)
    if args.lean:
        sys.stdout.buffer.write((block + "\n").encode())
        return
    module = Path(__file__).resolve().parents[1] / "SolveChess/Reflect/QueenData.lean"
    if block not in module.read_text(encoding="utf-8"):
        raise ValueError("Discovered attacks differ from the Lean proof. Compare --lean output.")
    out = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    for kind, table in [("home", home), ("exit", leaves)]:
        for board, line in table.values():
            out.writerow(["White", kind, board.halfmove_clock, " ".join(m.uci() for m in line)])


if __name__ == "__main__":
    main()

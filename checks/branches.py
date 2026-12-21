"""Share suffixes of guided mating plans across legal moves and starts.

A row names the move to play, a default continuation and any exceptions
to that default. Row zero hands the remaining position to the existing
checks-only solver. The result is still just a proposal for replay.
"""

from collections import Counter
from pathlib import Path
import sys

import chess


def push(board, move):
    if not board.push_uci(move):
        raise ValueError("Null move")


def start(path):
    board = chess.Board()
    for m in path.split():
        push(board, m)
    return board


def replies(board, move):
    push(board, move)
    return sorted(m.uci() for m in board.legal_moves)


def pack(source):
    table = {}
    starts = []

    def visit(board, paths):
        moves = {path[0] for path in paths}
        if len(moves) != 1:
            raise ValueError("Conflicting moves")
        move, = moves
        arms = {}
        for path in paths:
            if len(path) > 1:
                arms.setdefault(path[1], []).append(path[2:])
        children = {}
        for a in replies(board, move):
            branches = arms.pop(a, None)
            if branches is None:
                children[a] = 0
            else:
                board.push_uci(a)
                children[a] = visit(board, branches)
                board.pop()
        board.pop()
        if arms:
            raise ValueError("Illegal attack in hints")
        freq = Counter(children.values())
        common = min(freq, key=lambda i: (-freq[i], i), default=0)
        key = (move, common, tuple((a, i) for a, i in children.items() if i != common))
        return table.setdefault(key, len(table) + 1)

    for line in source:
        if line.startswith("start\t"):
            _, turns, clock, path = line.split("\t")
            paths = []
            starts.append((turns, clock, path, paths))
        elif starts and line.startswith("play ") and len(line.split()) % 2 == 0:
            paths.append(line.split()[1:])
        else:
            raise ValueError("Expected a start or play record")
    roots = []
    for turns, clock, path, paths in starts:
        index = visit(start(path), paths)
        roots.append(f"start {index} {turns} {clock} {path}")
    for (move, common, rest), i in table.items():
        yield " ".join([str(i), move, str(common), *(f"{a}:{j}" for a, j in rest)])
    yield from roots


def expand(source):
    table = {}
    used = set()

    def visit(board, i, left, path):
        if not left:
            raise ValueError("Exceeded turn limit")
        used.add(i)
        move, common, exceptions = table[i]
        attacks = replies(board, move)
        if not exceptions.keys() <= set(attacks):
            raise ValueError("Illegal exception")
        line = [*path, move]
        end = True
        for a in attacks:
            j = exceptions.get(a, common)
            if j:
                end = False
                board.push_uci(a)
                yield from visit(board, j, left - 1, [*line, a])
                board.pop()
        board.pop()
        if end:
            yield "play " + " ".join(line)

    for line in source:
        if line.startswith("start "):
            _, i, turns, clock, path = line.split(" ", 4)
            board = start(path)
            if board.halfmove_clock != int(clock) or not 1 <= int(turns) <= 20:
                raise ValueError("Wrong clock or turn limit")
            yield f"start\t{turns}\t{clock}\t{path}"
            yield from visit(board, int(i), int(turns), [])
            continue
        number, move, common, *edges = line.split()
        i = int(number)
        exceptions = {}
        for edge in edges:
            attack, ref = edge.split(":")
            if attack in exceptions:
                raise ValueError("Duplicate exception")
            exceptions[attack] = int(ref)
        if i != len(table) + 1 or any(j < 0 or j >= i for j in [int(common), *exceptions.values()]):
            raise ValueError("Expected sequential rows with backward references")
        table[i] = move, int(common), exceptions
    if not table or used != table.keys():
        raise ValueError("Missing or unused rows")


if __name__ == "__main__":
    action, file = sys.argv[1:]
    transform = {"pack": pack, "expand": expand}[action]
    for record in transform(Path(file).read_text(encoding="utf-8-sig").splitlines()):
        print(record)

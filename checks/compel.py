"""Audit the proposed replies in both actual opening histories with python-chess."""

from collections import Counter
from pathlib import Path
import sys

import chess

from direct import key
from lines import split, flip
from overlap import after


def audit(start, certificate, depth, budget):
    clock, opening = start.read_text(encoding="utf-8-sig").strip().split("\t")
    first = after(opening)
    if first.halfmove_clock != int(clock):
        raise ValueError("Wrong clock")
    plan, *paths = certificate.read_text(encoding="utf-8-sig").splitlines()
    for b, reverse in [(first, False), (split(first), True)]:
        tokens = iter(plan.split())
        counts = Counter()
        seen = set()
        history = chess.Board()
        for m in b.move_stack:
            seen.add(key(history))
            history.push(m)
            if key(history) in seen:
                raise ValueError("Repeated key on the way to the target")

        def move(word):
            parsed = chess.Move.from_uci(word)
            if not parsed:
                raise ValueError("Null move")
            return flip(parsed) if reverse else parsed

        def visit(n, left):
            tag = next(tokens)
            here = key(b)
            if here in seen or b.halfmove_clock >= 99:
                raise ValueError("A claim may be possible")
            seen.add(here)
            choices = {m for m in b.legal_moves if left or b.gives_check(m)}
            if tag.startswith("L"):
                if choices or tag != f"L{counts['leaves']}":
                    raise ValueError("Missing attack or wrong witness index")
                path = paths[counts["leaves"]].split()
                q = b.copy(stack=False)
                for word in path:
                    q.push_uci(move(word).uci())
                if not path or not q.is_checkmate():
                    raise ValueError("Missing cooperative mate")
                counts["leaves"] += 1
                counts["height"] = max(counts["height"], depth - n)
            else:
                if not n or not choices or int(tag) != len(choices):
                    raise ValueError("Wrong number of attacks")
                for _ in range(int(tag)):
                    a, d = move(next(tokens)), move(next(tokens))
                    choices.remove(a)
                    b.push(a)
                    middle = key(b)
                    if middle in seen or not b.is_legal(d):
                        raise ValueError("Repetition or illegal reply")
                    seen.add(middle)
                    cost = int(not b.is_check())
                    b.push(d)
                    counts["replies"] += 1
                    visit(n - 1, left - cost)
                    b.pop()
                    b.pop()
                    seen.remove(middle)
            seen.remove(here)

        visit(depth, budget)
        if next(tokens, None) is not None or counts["leaves"] != len(paths):
            raise ValueError("Unused proof data")
        if counts["height"] != depth:
            raise ValueError("Unexpected height")
        print(f"{'Reflected' if reverse else 'Direct'} verified {counts['replies']} replies "
              f"and {counts['leaves']} live endpoints")


if __name__ == "__main__":
    source, file, n, b = sys.argv[1:]
    audit(Path(source), Path(file), int(n), int(b))

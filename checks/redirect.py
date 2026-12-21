"""Build a small complete opening with two competing fifth replies."""

from pathlib import Path
import sys

import chess

from branches import start
from direct import key
from lines import split


prefix = "b1a3 e7e5 e2e3 f8b4 d1f3 b8c6 f3d5 e5e4 f2f4"
old = prefix + " e4f3"
new = prefix + " d8h4"
other = new.replace("f2f4", "f2f3")


def sample(folder):
    before, after = start(old), start(new)
    if not start(prefix).has_legal_en_passant() or not after.is_check():
        raise ValueError("Expected an en passant opportunity and a check")
    if (before.legal_moves.count(), after.legal_moves.count()) != (41, 3):
        raise ValueError("Unexpected replies")
    if not {new, other} <= set(Path("checks/redirect.txt").read_text().splitlines()):
        raise ValueError("Missing alternative")
    if key(before) != key(start(old.replace("f2f4", "f2f3"))):
        raise ValueError("The captures should transpose")
    for board in (before, after, start(other)):
        split(board)

    # Cover every deviation from the old path at its earliest clock.
    words = old.split()
    inputs = {}
    for first in chess.Board().legal_moves:
        b = start(first.uci() + " e7e5")
        while True:
            follow = first.uci() == words[0] and b.ply() < len(words)
            for a in b.legal_moves:
                if follow and a.uci() == words[b.ply()]:
                    continue
                b.push(a)
                row = b.halfmove_clock, " ".join(m.uci() for m in b.move_stack)
                k = key(b)
                inputs[k] = min(row, inputs.get(k, row))
                b.pop()
            if not follow:
                break
            b.push_uci(words[b.ply()])
            b.push_uci(words[b.ply()])
    for i in range(3, len(words), 2):
        inputs.pop(key(start(" ".join(words[:i]))), None)
    with (folder / "old.tsv").open("w", newline="\n") as out:
        for clock, path in sorted(inputs.values()):
            print(clock, path, sep="\t", file=out)
    (folder / "pool").write_text(old + "\n")
    (folder / "one").write_text(new + "\n")
    (folder / "replies").write_text(new + "\n" + other + "\n")


if __name__ == "__main__":
    sample(Path(sys.argv[1]))

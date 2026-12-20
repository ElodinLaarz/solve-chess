# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Replay all candidate moves, split the graph and export the independent Lean checks."""

from pathlib import Path
import sys

import chess

from lines import split
from loop_export import code, edges, source
from overlap import after


def load(file):
    cases = {}
    current = None
    for row in file.read_text(encoding="utf-8-sig").splitlines():
        if row.startswith("start\t"):
            _, turns, clock, path = row.split("\t")
            if path in cases or "0000" in path:
                raise ValueError("Repeated or invalid starting line")
            root = after(path)
            if root.halfmove_clock != int(clock) or root.turn or root.is_game_over():
                raise ValueError(f"Bad clock or wrong player at {path}")
            if split(root).is_game_over():
                raise ValueError(f"Ended split line at {path}")
            current = cases[path] = (root, {}, [])
            continue
        if current is None:
            raise ValueError("Missing root")
        root, choices, mates = current
        b = root.copy(stack=False)
        moves = row.split()
        if not moves or len(moves) % 2 == 0 or len(moves) > 2 * int(turns) or "0000" in moves:
            raise ValueError(f"Bad path at {row}")
        for word in moves:
            m = b.parse_uci(word)
            if b.turn == root.turn:
                if not b.gives_check(m):
                    raise ValueError(f"Expected a check at {word}")
                choices.setdefault(code(b), m)
            b.push(m)
        if b.is_checkmate():
            mates.append(moves)
    if not cases:
        raise ValueError("No candidates")
    return cases


def move(word):
    if len(word) == 4:
        p = "none"
    else:
        p = "some ." + chess.piece_name(chess.Move.from_uci(word).promotion)
    return f"⟨{word[:2]},{word[2:4]},{p}⟩"


def line(words):
    chunks = [", ".join(map(move, words[i:i + 5])) for i in range(0, len(words), 5)]
    return "[" + ",\n     ".join(chunks) + "]"


def export(file, folder):
    folder.mkdir(parents=True, exist_ok=True)
    cases = load(file)
    starts = []
    for i, (path, (root, choices, mates)) in enumerate(cases.items()):
        graph = edges(root, choices, root.turn)
        if not mates:
            raise ValueError(f"Missing liveness witness at {path}")
        print(f"{i}: {len(graph)} reachable keys, {sum(k % 2 for k in graph)} Black turns")
        text = source(root, choices, root.turn, f"SolveChess.Loop.Case{i}")
        (folder / f"Loop{i}.lean").write_text(text, encoding="utf-8", newline="\n")
        a, _, *tail = path.split()
        starts.append(f"def root{i} : Part.Site :=\n  ⟨4, {move(a)},\n    {line(tail)},\n"
                      f"    {root.halfmove_clock},\n    {line(min(mates, key=len))}⟩")
    out = [f"import Loop{i}" for i in range(len(cases))]
    out += ["import SolveChess.Reflect.ReplayParts", "", "namespace SolveChess.Loop",
            "open Square Replay", ""]
    for start in starts:
        out.extend([start, ""])
    out += ["end SolveChess.Loop", ""]
    (folder / "LoopData.lean").write_text("\n".join(out), encoding="utf-8", newline="\n")


if __name__ == "__main__":
    export(Path(sys.argv[1]), Path(sys.argv[2]))

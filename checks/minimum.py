"""Build the two castling alternatives and cover every other attack."""

from hashlib import sha256
from pathlib import Path
import subprocess
import sys

import chess

from direct import key
from lines import split
from overlap import after

common = "a2a4 e7e5 e2e3 f8b4 d1g4 b8c6 e1d1 e5e4 d1e1 c6b8 h2h3"
queen = "h2h3 e7e5 h1h2 f8b4 h2h1 d8g5 e2e3 g5d8 d1g4 e5e4 a2a4"
king = "a2a4 e7e5 a1a2 f8b4 a2a1 d8g5 e2e3 g5d8 d1g4 e5e4 h2h3"
later = "b1c3 e7e5 h2h3 f8b4 a2a4 b8c6 e2e3 c6b8 d1g4 e5e4 c3b1"


def row(b):
    return str(b.halfmove_clock) + "\t" + " ".join(m.uci() for m in b.move_stack)


def small(folder):
    # Supply every deviation along the king line, keeping the earliest clock.
    inputs = {}
    words = common.split()
    for m in chess.Board().legal_moves:
        b = after(m.uci() + " e7e5")
        while True:
            target = words[b.ply()] if m.uci() == words[0] else None
            for a in b.legal_moves:
                if a.uci() == target:
                    continue
                b.push(a)
                k = key(b)
                r = row(b)
                inputs[k] = min(r, inputs.get(k, r))
                b.pop()
            if not target or b.ply() + 1 == len(words):
                break
            b.push_uci(target)
            b.push_uci(words[b.ply()])
    # A transposition from a deviation must not shorten the test line.
    for i in range(3, len(words) + 1, 2):
        inputs.pop(key(after(" ".join(words[:i]))), None)
    q, k, p = map(after, (queen, king, common))
    if len({b.board_fen() for b in (p, q, k)}) != 1 or any(
        b.turn or b.halfmove_clock or b.has_legal_en_passant() for b in (p, q, k)
    ):
        raise ValueError("Different boards or clocks")
    if [b.castling_xfen() for b in (p, q, k)] != ["kq", "Qkq", "Kkq"]:
        raise ValueError("Unexpected castling rights")
    for b in (p, q, k):
        split(b)
    for b in (q, k):
        inputs[key(b)] = row(b)
    late = after(later)
    inputs[key(late)] = row(late)
    (folder / "requests.tsv").write_text("\n".join(sorted(inputs.values())) + "\n")
    (folder / "pool.txt").write_text(common + "\n")


def rebuild(rows, folder, omitted, swap):
    """Recompute from zero to test the incremental search on the small book."""
    def covers(ids):
        trial = folder / "trial.tsv"
        trial.write_text("".join(rows[i] + "\n" for i in ids))
        proc = subprocess.run(
            [folder.parent / "search", "--opening", folder / "requests.tsv",
             folder / "pool.txt", trial],
            stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True,
        )
        if proc.returncode and "Uncovered attack" not in proc.stderr:
            raise ValueError(proc.stderr)
        return not proc.returncode

    optional = {i for i in range(len(rows)) if covers([i])}
    if optional != omitted | swap or covers(optional):
        raise ValueError("Unexpected set of dispensable requests")
    # At least one of these seven is needed. Try each as the sole survivor.
    if {i for i in optional if covers(optional - {i})} != swap:
        raise ValueError("Independent rebuild disagrees with the two minima")
    print("Rebuilt all single removals and every candidate minimum from scratch")


def variants(source, folder, mode):
    """Check the witness format, identify the swap and materialize both omissions."""
    rows = source.read_text(encoding="utf-8-sig").splitlines()
    pairs, choices, dropped = [], [], []
    for line in (folder / "certificate.txt").read_text().splitlines():
        tag, *words = line.split()
        ids = [int(i) for i in words]
        if not all(0 <= i < len(rows) for i in ids):
            raise ValueError("Invalid source index")
        if tag == "pair" and len(ids) == 2:
            pairs.append(ids)
        elif tag == "choice":
            choices.append(ids)
        elif tag == "omit" and len(ids) == 1:
            dropped.extend(ids)
        else:
            raise ValueError(line)
    full = mode != "sample"
    expected = {"sample": (414, 1, 6), "full": (939667, 12, 2779),
                "delay": (939952, 12, 2992), "third": (939973, 12, 3010)}[mode]
    if (len(rows), len(pairs), len(set(dropped))) != expected or len(dropped) != expected[2]:
        raise ValueError("Unexpected reduction")
    if len({i for pair in pairs for i in pair}) != 2 * len(pairs) or len(choices) != 2:
        raise ValueError("Expected disjoint pairs with two feasible selections")
    for choice in choices:
        if not all(i in pair for i, pair in zip(choice, pairs, strict=True)):
            raise ValueError("Expected one representative per pair")
    omitted = set(dropped)
    if any(a in omitted or b not in omitted for a, b in pairs) or choices[0] != [a for a, _ in pairs]:
        raise ValueError("Omissions disagree with the first choice")
    swap = set(choices[0]) ^ set(choices[1])
    if {rows[i] for i in swap} != {row(after(queen)), row(after(king))}:
        raise ValueError("Expected only the castling alternatives to change")
    late = rows.index(row(after(later)))
    if (late not in omitted) != full:
        raise ValueError("Clock-one request should survive only in the full book")
    if not full:
        rebuild(rows, folder, omitted, swap)
    for name, ids in [("omit0", omitted), ("omit1", omitted ^ swap), ("both", omitted | swap)]:
        (folder / f"{name}.tsv").write_text("".join(rows[i] + "\n" for i in sorted(ids)))
        if name == "both":
            continue
        digest = sha256()
        for line in sorted(r for i, r in enumerate(rows) if i not in ids):
            digest.update((line + "\n").encode())
        (folder / f"{name}.sha").write_bytes((digest.hexdigest() + "  -\n").encode())
        print(f"{name} retains {len(rows) - len(ids)} requests, sha256 {digest.hexdigest()}")


if __name__ == "__main__":
    folder = Path(sys.argv[1])
    if len(sys.argv) == 2:
        small(folder)
    else:
        variants(Path(sys.argv[2]), folder, sys.argv[3])

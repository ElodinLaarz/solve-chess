# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Rebuild the shared attacks from the paired histories and verify every local reply."""

from collections import Counter
from pathlib import Path
import sys

import chess

from develop import balanced
from direct import key
from lines import split
from overlap import after


def read(folder, name):
    return (folder / name).read_text(encoding="utf-8-sig").splitlines()


def rows(folder, name):
    result = {}
    for row in read(folder, name + "-joint-book.tsv"):
        color, kind, clock, line = row.split("\t")
        b = after(line)
        if color != "White" or b.turn != chess.WHITE or int(clock) != b.halfmove_clock or line in result:
            raise ValueError(f"Bad opening {row}")
        if kind == "guard":
            b.halfmove_clock = 0
        elif kind == "exit":
            split(b)
        elif kind != "home":
            raise ValueError(kind)
        result[line] = kind, b, row
    return result


def direct_reply(b, clocks):
    for m in b.legal_moves:
        b.push(m)
        hit = clocks.get(key(b), 150) <= b.halfmove_clock or b.is_checkmate()
        b.pop()
        if hit:
            return True
    return False


def audit(folder, name, original, mode):
    edits = {}
    additions = {}
    links = []
    stem = name + "-" + mode
    for row in read(folder, stem + ".plan"):
        kind, *extra, line = row.split("\t")
        if kind == "use":
            token, = extra
            links.append((token, line))
        elif kind == "add":
            clock, = extra
            b = after(line)
            split(b)
            if int(clock) != b.halfmove_clock or line in additions or line in original:
                raise ValueError(f"Bad helper {row}")
            additions[line] = b
        elif kind in ("skip", "derive") and not extra:
            if line not in original or line in edits or (kind == "derive" and original[line][0] != "exit"):
                raise ValueError(f"Bad change {row}")
            if original[line][0] == "guard" or (mode == "fixed" and kind == "skip"):
                raise ValueError("Unpermitted removal")
            edits[line] = kind
        else:
            raise ValueError(f"Unexpected edit {row}")
    local = dict(additions)
    exits = {}
    solved = set(read(folder, name + "-circuits.tsv"))
    pending = []
    risks = 0
    for line, (kind, b, row) in original.items():
        if edits.get(line) == "skip":
            continue
        if kind != "exit" or edits.get(line) == "derive":
            local[line] = b
        else:
            exits[line] = b
            if row not in solved:
                pending.append(row)
                risks += not balanced(b)
    if name.endswith("-material") and risks:
        raise ValueError("Exit failed the material filter")
    if pending != read(folder, stem + ".tsv") or len(exits) != len(pending) + len(solved):
        raise ValueError("Exit list or clocks changed")
    clocks = {key(b): b.halfmove_clock for b in [*local.values(), *exits.values()]}
    if len(clocks) != len(local) + len(exits):
        raise ValueError("Duplicate board")
    starts = {key(b) for b in local.values() if len(b.move_stack) == 2 and not b.halfmove_clock}
    if starts != {key(after(m.uci() + " e7e5")) for m in chess.Board().legal_moves}:
        raise ValueError("Missing first move")

    sources = {}
    for token, line in links:
        b = exits[line].copy()
        b.push_uci(token)
        if key(b) in sources or b.is_game_over() or b.halfmove_clock >= 99:
            raise ValueError("Invalid source")
        split(b)
        sources[key(b)] = b, line, token
    used = set()
    counts = Counter()
    for line, board in local.items():
        b = board.copy(stack=False)
        for attack in list(b.legal_moves):
            b.push(attack)
            if direct_reply(b, clocks):
                counts["direct"] += 1
            else:
                q, source, token = sources[key(b)]
                if q.halfmove_clock > b.halfmove_clock or b.halfmove_clock >= 99:
                    raise ValueError(f"Wrong clock at {line} {attack}")
                check = after(line)
                check.push_uci(attack.uci())
                if check.halfmove_clock != b.halfmove_clock or key(split(check)) != key(split(q)):
                    raise ValueError("Inconsistent paired histories")
                used.add(key(b))
                counts["shared"] += 1
                counts["ep"] += q.ep_square != b.ep_square
                counts["later"] += q.halfmove_clock < b.halfmove_clock
                print(stem, line, attack.uci(), b.halfmove_clock, source, token,
                      q.halfmove_clock, sep="\t")
            b.pop()
    if len(used) != len(links):
        raise ValueError(f"{len(links) - len(used)} unused links")
    print(f"{stem} has {len(pending)} requests, {risks} material flags, {len(links)} keys, "
          f"{counts['direct']} direct, {counts['shared']} shared, {counts['ep']} different targets, "
          f"{counts['later']} earlier sources", file=sys.stderr)
    return {key(exits[line]): exits[line].halfmove_clock for line in exits if original[line][2] not in solved}


def main(folder, *names):
    revised = {}
    for name in names or ["queen", "queen-material"]:
        original = rows(folder, name)
        for mode in ["fixed", "revised"]:
            remaining = audit(folder, name, original, mode)
            if mode == "revised":
                revised[name] = remaining
    if "queen" in revised and "queen-material" in revised:
        left, right = revised["queen"], revised["queen-material"]
        common = left.keys() & right.keys()
        equal = sum(left[k] == right[k] for k in common)
        print(f"Revised plans share {len(common)} keys with {equal} equal clocks", file=sys.stderr)


if __name__ == "__main__":
    main(Path(sys.argv[1]), *sys.argv[2:])

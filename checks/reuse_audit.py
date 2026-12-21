# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Audit transfers, closed graphs and returns independently with python-chess."""

from collections import Counter
from pathlib import Path
import sys

import chess

from direct import key
from lines import split
from overlap import after


def move(b, word):
    if word == "0000":
        raise ValueError("Null move")
    q = b.copy(stack=False)
    q.push_uci(word)
    return q


def store(table, b):
    k = key(b)
    if k not in table or b.halfmove_clock < table[k].halfmove_clock:
        table[k] = b


def meets(table, b):
    target = table.get(key(b))
    return target is not None and target.halfmove_clock <= b.halfmove_clock


def borrow(kept, b):
    """Look for a retained request with more White rights or no Black EP."""
    k = key(b)
    rooks = b.rooks & b.occupied_co[chess.WHITE] & chess.BB_RANK_1
    for ep in [k[-1], None]:
        for add in [0, chess.BB_A1, chess.BB_H1, chess.BB_A1 | chess.BB_H1]:
            if add and (add & rooks != add or b.king(chess.WHITE) != chess.E1):
                continue
            candidate = kept.get((*k[:-2], b.castling_rights | add, ep))
            if candidate is None or candidate.halfmove_clock > b.halfmove_clock:
                continue
            if k[-1] != ep:
                shadow = b.copy(stack=False)
                shadow.ep_square = None
                if shadow.turn or shadow.halfmove_clock >= 99 or not any(shadow.legal_moves):
                    raise ValueError("Cannot extract an actual reply")
                for m in list(shadow.legal_moves):
                    x, y = move(shadow, m.uci()), move(b, m.uci())
                    if key(x) != key(y) or x.halfmove_clock > y.halfmove_clock:
                        raise ValueError("Reply does not transfer")
            return candidate
    raise ValueError(f"Missing transfer for {b.fen()}")


def closed(table):
    for b in table.values():
        options = (key(move(b, m.uci())) in table for m in b.legal_moves)
        if not (all(options) if b.turn else any(options)):
            raise ValueError(f"Unanswered move at {b.fen()}")


def audit(source, plan, remaining):
    rows = source.read_text(encoding="utf-8-sig").splitlines()
    kept, grants, holds, known = {}, {}, {}, {}
    replies, intermediate = [], {}
    seen, removed = set(), set()
    stats = Counter()
    root = branch = None
    for hint in plan.read_text(encoding="utf-8-sig").splitlines():
        kind, token, *tail = hint.split()
        if kind == "via":
            steps = [token, *tail]
            if branch is None or len(steps) % 2:
                raise ValueError("Expected a continuation in move pairs after a reply")
            q = branch
            for a, d in zip(steps[::2], steps[1::2]):
                p = move(q, a)
                store(intermediate, p)
                q = move(p, d)
                replies.append(q)
            continue
        branch = None
        if kind == "line":
            if root is None:
                raise ValueError("Missing start")
            b = root
            for word in [token, *tail]:
                b = move(b, word)
                store(holds, b)
            continue
        root = None
        i = int(token)
        if i in seen or not 0 <= i < len(rows):
            raise ValueError("Invalid row index")
        seen.add(i)
        clock, path = rows[i].split("\t")
        if "0000" in path:
            raise ValueError("Null move")
        b = after(path)
        other = split(b)
        if b.turn or b.halfmove_clock != int(clock) or key(b) in known:
            raise ValueError(f"Invalid row {i}")
        stats["repeated"] += b.is_repetition(2) or other.is_repetition(2)
        # Keep only the endpoint after both histories and clocks were checked.
        b = b.copy(stack=False)
        known[key(b)] = b
        if kind == "keep" and not tail:
            store(kept, b)
            continue
        removed.add(i)
        if kind == "hold":
            test = b
            for word in tail:
                test = move(test, word)
            if not test.is_checkmate():
                raise ValueError("Missing mate witness")
            root = b
            stats["hold"] += 1
            store(holds, b)
        elif kind == "grant" and not tail:
            store(grants, b)
        elif kind == "reply" and len(tail) == 1:
            branch = move(b, tail[0])
            replies.append(branch)
        else:
            raise ValueError(f"Bad hint {hint}")

    closed(holds)
    for b in grants.values():
        provider = borrow(kept, b)
        rights = provider.castling_rights != b.castling_rights
        ep = key(b)[-1] != key(provider)[-1]
        stats["both" if rights and ep else "rights" if rights else "ep"] += 1
    for q in replies:
        for a in q.legal_moves:
            stats["attacks"] += 1
            p = move(q, a.uci())
            if p.is_checkmate():
                raise ValueError("Allowed mate")
            if key(p) not in holds and not meets(known, p) and not meets(intermediate, p):
                borrow(kept, p)
                stats["indirect"] += 1
    expected = [line for i, line in enumerate(rows) if i not in removed]
    if expected != remaining.read_text(encoding="utf-8-sig").splitlines():
        raise ValueError("Changed an untouched request or removed the wrong row")
    print(f"{len(holds)} closed keys, {stats['hold']} starts, {len(replies)} returns, "
          f"{stats['attacks']} attacks, {stats['indirect']} via transfers")
    print(f"{stats['rights']} castling only, {stats['ep']} en passant only, "
          f"{stats['both']} both, {stats['repeated']} repeated endpoints")
    print(f"Verified {len(removed)} removed, {len(expected)} remain")


if __name__ == "__main__":
    audit(*map(Path, sys.argv[1:]))

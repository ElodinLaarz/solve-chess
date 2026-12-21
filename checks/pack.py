# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Minimize the number of exits for a fixed table of attacking turns."""

import argparse
import csv
from functools import cache
import heapq
from pathlib import Path
import struct
import sys

from counter import load
from direct import key
from replies import insert
from sixth import allows_mate


def compact(k):
    """Lossless packing keeps the million candidate keys small."""
    return struct.pack("<8Q?Qb", *k[:-1], -1 if k[-1] is None else k[-1])


def moves(board):
    replies = []
    for move in board.generate_legal_moves():
        board.push(move)
        replies.append((key(board), board.halfmove_clock, move))
        board.pop()
    return replies


def options(home, attacks, old):
    """Collect shared destinations and one fallback per uncovered attack."""
    owners, shared, kept, fallback = {}, {}, [], []
    for board, line in attacks.values():
        replies = moves(board)
        if any(k in home and home[k][0].halfmove_clock <= t for k, t, _ in replies):
            continue
        i = len(kept)
        kept.append((board, line))
        # Any endpoint reaching only this attack can be replaced by a
        # previous reply when minimizing the total number of endpoints.
        previous = next((compact(k) for k, _, _ in replies if k in old), None)
        if previous is None:
            raise ValueError(f"No original exit after {line}")
        fallback.append(previous)
        for k, _, _ in replies:
            dest = compact(k)
            if dest in owners:
                shared.setdefault(dest, {owners[dest]}).add(i)
            else:
                owners[dest] = i
    return kept, shared, fallback


def components(graph):
    seen = set()
    for root in range(len(graph)):
        if root not in seen:
            group = {root}
            todo = [root]
            while todo:
                for i in graph[todo.pop()] - group:
                    group.add(i)
                    todo.append(i)
            seen.update(group)
            yield frozenset(group)


def select(old, shared, fallback):
    """A destination covers exactly the attacks with that legal reply."""
    known = {compact(k) for k in old}
    graph = [set() for _ in fallback]
    choices = [[k] for k in fallback]
    groups = {k: {i} for i, k in enumerate(fallback)}
    groups.update(shared)
    for dest, rows in shared.items():
        for i in rows:
            graph[i].update(rows - {i})
            if fallback[i] != dest:
                choices[i].append(dest)

    @cache
    def cover(rest):
        if not rest:
            return 0, 0, ()
        i = min(rest, key=lambda j: (len(graph[j] & rest), j))
        candidates = []
        for dest in choices[i]:
            size, fresh, tail = cover(rest - groups[dest])
            candidates.append((size + 1, fresh + (dest not in known), (dest,) + tail))
        return min(candidates)

    chosen = []
    for group in components(graph):
        chosen.extend(cover(group)[2])
    return graph, set(chosen)


def pack(graph):
    """Greedy independent set. Verify the result directly on the boards."""
    todo = set(range(len(graph)))
    heap = [(len(neighbors), i) for i, neighbors in enumerate(graph)]
    heapq.heapify(heap)
    while heap:
        _, i = heapq.heappop(heap)
        if i in todo:
            yield i
            gone = graph[i] & todo | {i}
            todo -= gone
            for j in gone:
                for s in graph[j] & todo:
                    heapq.heappush(heap, (len(graph[s] & todo), s))


def disjoint(home, packed):
    """No packed attack can reach home or share an exit with another."""
    seen = set()
    for board, line in packed:
        here = set()
        for k, clock, _ in moves(board):
            if k in home and home[k][0].halfmove_clock <= clock:
                raise ValueError(f"Internal reply after {line}")
            here.add(compact(k))
        if not here or seen & here:
            raise ValueError(f"No replies or overlapping replies after {line}")
        seen.update(here)


def reconstruct(kept, chosen):
    exits = {}
    for board, line in kept:
        reply = next(m for k, _, m in moves(board) if compact(k) in chosen)
        board.push(reply)
        insert(exits, board, line + (reply,))
        board.pop()
    return exits


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="TSV exported by checks/counter.py")
    parser.add_argument("--witness", type=Path, help="save the disjoint attacks as UCI prefixes")
    args = parser.parse_args()
    home, attacks, old = load(args.source)
    kept, shared, fallback = options(home, attacks, old)
    graph, chosen = select(old, shared, fallback)
    packed = [kept[i] for i in pack(graph)]
    disjoint(home, packed)
    exits = reconstruct(kept, chosen)
    print(f"{len(attacks) - len(kept)} internal replies, {len(packed)} disjoint attacks, "
          f"{len(exits)} exits, {len(exits.keys() - old)} new keys", file=sys.stderr)
    if len(packed) != len(exits):
        raise ValueError("The two bounds on the number of exits differ")
    if (len(home), len(exits)) != (3808, 29930):
        raise ValueError("Unexpected counts for the d-file table")
    for k in exits.keys() - old:
        board, line = exits[k]
        if allows_mate(board):
            raise ValueError(f"New exit allows immediate mate after {line}")
    if args.witness:
        with args.witness.open("w", encoding="utf-8") as out:
            for _, line in packed:
                print(" ".join(m.uci() for m in line), file=out)
    out = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    for kind, table in [("home", home), ("exit", exits)]:
        for board, line in table.values():
            out.writerow(["White", kind, board.halfmove_clock, " ".join(m.uci() for m in line)])


if __name__ == "__main__":
    main()

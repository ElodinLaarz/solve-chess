"""Replay each common policy without using a position to choose a move."""

import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path

import chess

from branches import start
from lines import flip, split


def policies(path):
    rows = []
    for line in path.read_text(encoding="utf-8-sig").splitlines():
        tag, *moves = line.split()
        if tag == "hold":
            if int(moves[0]) != len(rows):
                raise ValueError("Expected plans in start order")
            rows.append({})
        elif tag == "line" and rows and len(moves) % 2 == 1:
            for i in range(0, len(moves), 2):
                history = tuple(moves[1:i:2])
                if rows[-1].setdefault(history, moves[i]) != moves[i]:
                    raise ValueError("Conflicting choices within a plan")
        else:
            raise ValueError("Malformed path")
    return rows


class CannotExtend(ValueError):
    """An existing instruction fails even if we can fill every missing branch."""


def play(board, answers, seen, reflected, history=(), missing=None):
    """Consult only the moves observed since entry into the script."""
    seen.add(history)
    if board.is_game_over():
        raise CannotExtend("Expected live play")
    if missing is not None and history not in answers:
        missing.add(history)
        return 0
    choice = chess.Move.from_uci(answers[history])
    move = flip(choice) if reflected else choice
    if not board.is_legal(move):
        raise CannotExtend("Illegal prescription")
    board.push(move)
    longest = 1
    if not board.is_checkmate():
        if board.is_game_over(claim_draw=True):
            raise CannotExtend("The opponent can avoid mate")
        for a in list(board.legal_moves):
            board.push(a)
            token = (flip(a) if reflected else a).uci()
            depth = play(board, answers, seen, reflected, history + (token,), missing)
            longest = max(longest, depth + 2)
            board.pop()
    board.pop()
    return longest


def advanced(line):
    king = "e1"
    for move in line.split()[::2]:
        if move[:2] == king:
            king = move[2:4]
    return int(king[1]) >= 4


def gaps(board, answers, reflected):
    missing = set()
    try:
        play(board, answers, set(), reflected, missing=missing)
    except CannotExtend:
        return None
    return missing


def survey(path, scripts):
    """Stop at each first unknown instruction. Check every known sibling."""
    counts = [Counter() for _ in scripts]
    total = possible = close = 0
    with path.open() as rows:
        for row in rows:
            clock, line = row.split("\t")
            if not advanced(line):
                continue
            total += 1
            direct = start(line)
            other = split(direct)
            if direct.halfmove_clock != int(clock):
                raise ValueError("Wrong entry clock")
            sizes = []
            for answers, tally in zip(scripts, counts):
                result = gaps(direct.copy(), answers, False)
                if result != gaps(other.copy(), answers, True):
                    raise ValueError("Different gaps in the two orders")
                if result is not None:
                    tally[len(result)] += 1
                    sizes.append(len(result))
            possible += bool(sizes)
            close += min(sizes, default=-1) == 2
    for i, tally in enumerate(counts, 1):
        print(f"Script {i} covers {tally[0]} unchanged, "
              f"{sum(tally.values()) - tally[0]} with only gaps, {tally[2]} with two gaps")
    print(f"Of {total} advanced kings, {possible} pass at least one partial script")
    print(f"Exactly two gaps at best for {close} pairs, "
          f"one gap for {sum(t[1] for t in counts)} scripts across all pairs")


def verify(folder, sizes):
    rows = policies(folder / "plan")
    roots = (folder / "timed.tsv").read_text().splitlines()
    if len(rows) != len(roots) or min(sizes) < 2 or sum(sizes) > len(rows):
        raise ValueError("Missing plans or invalid group sizes")
    offset = 0
    representatives = []
    scripts = []
    for size in sizes:
        representatives.append(offset)
        answers = {}
        for row in rows[offset:offset + size]:
            for history, choice in row.items():
                if answers.setdefault(history, choice) != choice:
                    raise ValueError(f"Conflicting moves after {history}")
        lengths = Counter()
        for i in range(offset, offset + size):
            turns, clock, line = roots[i].split("\t")
            direct = start(line)
            for reflected, b in enumerate([direct, split(direct)]):
                seen = set()
                if b.halfmove_clock != int(clock):
                    raise ValueError("Wrong clock")
                depth = play(b, answers, seen, reflected)
                if depth > 2 * int(turns) - 1 or seen != rows[i].keys():
                    raise ValueError("Path or deadline mismatch")
                lengths[depth] += 1
        offset += size
        scripts.append(answers)
        print(f"{size} pairs, {len(answers)} decisions, {max(lengths)} plies")
    # One representative per proposed group, including each singleton.
    # These give a matching lower bound for reproducing the recorded
    # choices. Alternative mating moves could change this minimum.
    representatives.extend(range(offset, len(rows)))
    for i, j in combinations(representatives, 2):
        a, b = rows[i], rows[j]
        if not any(a[k] != b[k] for k in a.keys() & b.keys()):
            raise ValueError(f"No conflicting history for representatives {i} and {j}")
    print(f"{len(representatives)} pairwise incompatible plans among {len(rows)}")
    return scripts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder", type=Path)
    parser.add_argument("sizes", type=int, nargs="+")
    parser.add_argument("--remaining", type=Path)
    args = parser.parse_args()
    scripts = verify(args.folder, args.sizes)
    if args.remaining:
        survey(args.remaining, scripts)

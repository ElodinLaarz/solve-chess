"""Join checked plans and try forced checks at missing script branches."""

from collections import Counter
from pathlib import Path
import sys

from branches import start
from lines import split
from scripts import advanced, gaps, policies


def collect(pool):
    """Offer legal paths. Only the independent replays can remove a request."""
    for path in (pool, Path(__file__).with_name("chains.txt")):
        with path.open(encoding="utf-8-sig") as source:
            for row in source:
                print(row.rstrip())
    for folder, requests, paths in (
        ("advance/full0", "next.tsv", "tree.txt"),
        ("branches", "roots.tsv", "plan"),
        ("scripts", "roots.tsv", "plan"),
    ):
        directory = Path(".lake") / folder
        starts = [row.split("\t")[1] for row in (directory / requests).read_text().splitlines()]
        root = None
        with (directory / paths).open(encoding="utf-8-sig") as plan:
            for row in plan:
                tag, *moves = row.split()
                if tag == "hold":
                    root = starts[int(moves[0])]
                elif tag == "line" and root:
                    print(root, *moves)
                else:
                    raise ValueError("Expected an independent mating tree")


def reached(board, history, script):
    """Reconstruct a position for search. Replay later checks the real history."""
    q = board.copy(stack=False)
    for i, token in enumerate(history):
        q.push_uci(script[history[:i]])
        q.push_uci(token)
    return q


def forced(board):
    """List checks with zero or one reply, scoring immediate mate as one."""
    result = {}
    for move in list(board.legal_moves):
        board.push(move)
        if board.is_check():
            replies = iter(board.legal_moves)
            first = next(replies, None)
            if next(replies, None) is None:
                result[move.uci()] = int(first is None)
        board.pop()
    return result


def additions(boards, old, script):
    # Intersect the legal choices for every board sharing an observation.
    # Prefer the check that mates on the most boards, breaking ties by UCI.
    options = {}
    for i, missing in old.items():
        for h in missing:
            if h in options and not options[h]:
                continue
            choices = forced(reached(boards[i], h, script))
            if h in options:
                choices = {m: v + choices[m] for m, v in options[h].items() if m in choices}
            options[h] = choices
    return {h: min(moves, key=lambda m: (-moves[m], m))
            for h, moves in options.items() if any(moves.values())}


def extend(boards, script):
    current = {}
    for i, board in enumerate(boards):
        missing = gaps(board.copy(), script, False)
        if missing is not None:
            current[i] = missing
    sizes = [sum(map(len, current.values()))]
    steps = []
    while more := additions(boards, current, script):
        script.update(more)
        steps.append(len(more))
        for i, old in current.items():
            board = boards[i]
            left = gaps(board.copy(), script, False)
            if left is None or left != gaps(split(board), script, True):
                raise ValueError("An instruction failed or the two orders disagree")
            if len(left) > len(old):
                raise ValueError("More unfinished branches")
            current[i] = left
        sizes.append(sum(map(len, current.values())))
        if sizes[-1] >= sizes[-2]:
            raise ValueError("No decrease in unfinished branches")
    print(f"{len(current)} partial matches, added {steps} checks, missing branches {sizes}")
    return current, steps, sizes


def survey(folder):
    # Count actual opening returns separately from partial script matches.
    rows = Path(".lake/scripts/full/remaining.tsv").read_text().splitlines()
    checks = Counter()
    with (folder / "plan").open() as plan:
        for line in plan:
            if line.startswith("reply "):
                _, index, move = line.split()
                board = start(rows[int(index)].split("\t")[1])
                board.push_uci(move)
                checks[board.is_check()] += 1
    if checks != {True: 62, False: 3}:
        raise ValueError("Different starting replies")
    print("62 initial checks and 3 other returns")

    with (folder / "remaining.tsv").open() as source:
        boards = [start(line) for _, line in (row.split("\t") for row in source) if advanced(line)]
    rows = policies(Path(".lake/scripts/plan"))
    groups = []
    for i, j, counts, totals in (
        (0, 5, [800, 9], [7143, 5818, 5726]),
        (5, 9, [886, 36], [8197, 6034, 5778]),
    ):
        script = {}
        for row in rows[i:j]:
            for h, move in row.items():
                if script.setdefault(h, move) != move:
                    raise ValueError("Conflicting script moves")
        after, steps, sizes = extend(boards, script)
        if steps != counts or sizes != totals or any(not g for g in after.values()):
            raise ValueError("Unexpected residual tree")
        groups.append(after)

    single = {i for group in groups for i, left in group.items() if len(left) == 1}
    if len(boards) != 283 or len(groups[0].keys() | groups[1].keys()) != 114:
        raise ValueError("Unexpected number of matches")
    if len(single) != 3 or any(groups[1].get(i) != {("g4g3",)} for i in single):
        raise ValueError("Unexpected single escapes")
    expected = {(folder.parent / f"{m}.tsv").read_text().strip().split("\t")[1]
                for m in ("d2d4", "d2d3", "h2h4")}
    actual = {" ".join(m.uci() for m in boards[i].move_stack) + " d7d5 g4g3" for i in single}
    if actual != expected or script[()] != "d7d5" or script.get(("g4h5",)) != "g7g6":
        raise ValueError("Opening histories disagree with the escape tests")
    print("114 of 283 match a partial script, 3 with one remaining escape")


if __name__ == "__main__":
    if len(sys.argv) != 3 or sys.argv[1] not in ("pool", "survey"):
        raise SystemExit("Use chains.py pool POOL or chains.py survey RESULT_DIR")
    (collect if sys.argv[1] == "pool" else survey)(Path(sys.argv[2]))

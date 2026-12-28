# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2", "psutil==7.1.0"]
# ///
"""Could a perpetual check settle a development target? A probe, not a proof.

White plays only checks and Black every legal reply. A line succeeds when it
mates, returns to a position in the defense or reaches a proved exit. If
this finds nothing, a rule for repeated checks has nothing to match here.

    uv run tools/region_checks.py --seconds 20
"""
import argparse
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import chess

sys.path.insert(0, str(Path(__file__).resolve().parent))
import region_baseline as baseline  # noqa: E402
import regionlib as lib  # noqa: E402


class Checks(baseline.Search):
    def moves(self, b):
        moves = sorted(b.legal_moves, key=chess.Move.uci)
        if b.turn == chess.BLACK:
            return moves
        return [m for m in moves if b.gives_check(m)]


def probe(row, seconds):
    b = lib.target(row)
    starts = [("now", b)]
    if b.turn == chess.BLACK:
        after = []
        for m in b.legal_moves:
            c = b.copy(stack=False)
            c.push(m)
            after.append(c)
        starts = [("each reply", c) for c in after]
    end = time.perf_counter() + seconds
    held, deepest = 0, 0
    for _, c in starts:
        found = False
        for plies in range(2, 60, 2):
            s = Checks((baseline.lone_king, baseline.wrong_bishop))
            try:
                found = s.solve(c, plies, end) is not None
            except baseline.OutOfTime:
                return row["id"], held, len(starts), deepest, "time"
            deepest = max(deepest, plies)
            if found or not s.horizon:
                break
        held += found
        if not found and b.turn == chess.BLACK:
            break  # One reply without a perpetual is enough.
    return row["id"], held, len(starts), deepest, "done"


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--seconds", type=float, default=20)
    p.add_argument("--workers", type=int, default=8)
    a = p.parse_args()
    for name in ("opening", "endings"):
        rows = lib.load(name, "dev")
        with ProcessPoolExecutor(a.workers) as pool:
            out = list(pool.map(probe, rows, [a.seconds] * len(rows)))
        good = [i for i, held, n, _, _ in out if held == n]
        cut = sum(s == "time" for *_, s in out)
        print(f"{name}: checks alone hold {len(good)} of {len(rows)} {good}, {cut} ran out of time")


if __name__ == "__main__":
    main()

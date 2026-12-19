"""Replay the fifth-turn proof with bounded parallelism using Lake's cache."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess


ROOT = Path(__file__).resolve().parents[1]
FIFTH = ROOT / "SolveChess" / "Fifth"


def build(target):
    subprocess.run(
        ["lake", "build", target, "--wfail"],
        cwd=ROOT,
        env={**os.environ, "LEAN_NUM_THREADS": "1"},
        check=True,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1,
                        help="maximum concurrent Lean processes for the opening branches")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")

    # Build shared dependencies once, then check each branch independently.
    for module in ("Shelter.Opening", "Fifth.Sound", "Fifth.Replay"):
        build("SolveChess." + module)

    branches = sorted(FIFTH.glob("*/*.lean"))
    targets = [".".join(p.relative_to(ROOT).with_suffix("").parts) for p in branches]
    with ThreadPoolExecutor(max_workers=args.jobs) as workers:
        for _ in workers.map(build, targets):
            pass
    # Lean checks the list of first moves against its own move generator.
    build("SolveChess.Fifth.Result")
    build("SolveChess.Fifth.Reduced")


if __name__ == "__main__":
    main()

"""Replay the fifth-turn proof with bounded parallelism using Lake's cache."""

import argparse
from pathlib import Path
import subprocess


ROOT = Path(__file__).resolve().parents[1]
FIFTH = ROOT / "SolveChess" / "Fifth"


def build(*targets):
    subprocess.run(
        ["lake", "build", *targets, "--wfail"],
        cwd=ROOT,
        check=True,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1,
                        help="maximum branch targets per Lake batch, as in CI")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")

    # One Lake process owns the cache. A failed batch stops the loop
    # before any later branch or combined theorem can start.
    build("SolveChess.Fifth.Replay")
    branches = sorted(FIFTH.glob("*/*.lean"))
    targets = [".".join(p.relative_to(ROOT).with_suffix("").parts) for p in branches]
    for start in range(0, len(targets), args.jobs):
        build(*targets[start:start + args.jobs])
    build("SolveChess.Fifth.Result", "SolveChess.Fifth.Reduced")


if __name__ == "__main__":
    main()

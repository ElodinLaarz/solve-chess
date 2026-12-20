# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Compare new obligations by repetition key, including changes of clock."""

from collections import Counter
from pathlib import Path
import sys

from combine import table
from develop import balanced
from sixth import allows_mate


def compare(tag, before, after, expected):
    shared = before.keys() & after.keys()
    clocks = Counter((after[k].halfmove_clock > before[k].halfmove_clock)
                     - (after[k].halfmove_clock < before[k].halfmove_clock) for k in shared)
    removed, added = len(before) - len(shared), len(after) - len(shared)
    if (removed, added, clocks[-1], clocks[0], clocks[1]) != expected:
        raise ValueError(f"Unexpected change for {tag}")
    print(f"{tag}: {removed} removed, {added} added, {len(shared)} shared, "
          f"clocks lower {clocks[-1]}, unchanged {clocks[0]}, higher {clocks[1]}")


if __name__ == "__main__":
    old, material, tactical, legal = map(lambda name: table(Path(name)), sys.argv[1:])
    compare("Compact to material", old, material, (3833, 1585, 197, 19389, 0))
    compare("Compact to tactical", old, tactical, (4681, 1992, 197, 18541, 0))
    compare("Material to tactical", material, tactical, (877, 436, 0, 20294, 0))
    lost = sum(not balanced(tactical[k]) for k in tactical.keys() - material.keys())
    immediate = sum(allows_mate(legal[k]) for k in legal.keys() - tactical.keys())
    if lost != 435 or immediate != 4:
        raise ValueError("Unexpected filter results")
    print(f"{lost} tactical exits fail the material filter, {immediate} legal exits allow mate in one")

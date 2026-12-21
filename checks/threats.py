# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Generate independent proofs and assemble their shared strategies."""

from pathlib import Path
import sys

from reuse_proof import export


def collection(pairs, wins):
    chunks = ["import SolveChess.Reflect.Threats"]
    chunks += [f"import Pair{i}" for i in pairs]
    chunks += [f"import Win{i}" for i in wins]
    chunks.append("""
namespace SolveChess.Reflect.Split.Develop.Threats.Collection

open Finish

set_option Elab.async false
set_option maxRecDepth 36000
set_option maxHeartbeats 100000000
""")
    for i in pairs:
        chunks.append(f"""open SolveChess.ReuseProof.Case{i} in
def hold{i} : Hold := ⟨site, graph, rfl, tested, reached⟩
""")
    for i in wins:
        chunks.append(f"""open ReuseWin{i} in
def attack{i} : Attack :=
  ⟨plan0, List.all_eq_true.mp ReuseWin{i}.passed _ (by simp [plans, group0]), by decide +kernel⟩
""")
    chunks.append("def holds : List Hold := [" + ", ".join(f"hold{i}" for i in pairs) + "]")
    chunks.append("def attacks : List Attack := [" + ", ".join(f"attack{i}" for i in wins) + "]")
    chunks.append("\nend SolveChess.Reflect.Split.Develop.Threats.Collection\n")
    return "\n".join(chunks)


def build(source, plan, folder, checks=False):
    n, m = export(source, plan, folder, quiet=0 if checks else 4)
    sample = collection([0, 2], [0, 2]) if checks else collection([0, 9, 21], [0, 4])
    (folder / "All.lean").write_text(collection(range(n), range(m)), encoding="utf-8", newline="\n")
    (folder / "Sample.lean").write_text(sample, encoding="utf-8", newline="\n")


if __name__ == "__main__":
    build(*map(Path, sys.argv[1:4]), checks=sys.argv[4:] == ["--checks"])

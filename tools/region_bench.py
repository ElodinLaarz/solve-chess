# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2", "psutil==7.1.0"]
# ///
"""Measure region experiments. Lean's kernel decides every result.

    uv run tools/region_bench.py audit
    uv run tools/region_bench.py selftest
    uv run tools/region_bench.py replay --family FourPawn --method explicit --fresh
    uv run tools/region_bench.py evaluate --set opening --split dev --method baseline

Results go to .lake/regions/<run>/. Each line of results.jsonl describes one
target or one replay.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import platform
import subprocess
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path

import psutil

sys.path.insert(0, str(Path(__file__).resolve().parent))
import cells as cells_  # noqa: E402
import region_baseline as baseline  # noqa: E402
import regionlib as lib  # noqa: E402

if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf8")

FAMILIES = ("TwoPawn", "Adjacent", "FourPawn")
SEARCH = {"dev": 12 * 60, "test": 60 * 60}
REPLAY = {"dev": 18 * 60, "test": 90 * 60}
STATUSES = ("proved", "opposite_proved", "open", "timeout", "memory_limit", "storage_limit",
            "invalid")

# Each method names its exits for the search and its Lean rule for the proof.
METHODS = {
    # The baseline with pawn endings solved by cells as one more exit.
    "cells": dict(exits=lambda: (baseline.lone_king, cells_.PawnEndings()),
                  imports=["SolveChess.Regions.Credit", "SolveChess.Cells.Sound"],
                  rule="Cells.bound .black (loneKing .black) cells",
                  rule_ok="fun p => Cells.sound (loneKing_ok _ .black) "
                          "(fun _ h => loneKing_eq_zero h) cells_ok p",
                  respects="Cells.respects .black (loneKing_respects .black) cells"),
    "baseline": dict(exits=lambda: (baseline.lone_king,), imports=["SolveChess.Regions.Credit"],
                     rule="loneKing .black", rule_ok="loneKing_ok _ .black",
                     respects="loneKing_respects .black"),
}


def facts() -> dict:
    run = lambda *a: subprocess.run(a, cwd=lib.ROOT, capture_output=True, text=True).stdout.strip()
    return {
        "revision": run("git", "rev-parse", "HEAD"),
        "modified": bool(run("git", "status", "--porcelain")),
        "toolchain": (lib.ROOT / "lean-toolchain").read_text().strip(),
        "platform": platform.platform(), "threads": os.cpu_count(),
        "memory_bytes": psutil.virtual_memory().total, "memory_cap_bytes": lib.memory_cap(),
        "manifest": hashlib.sha256((lib.FIXTURES / "MANIFEST.sha256").read_bytes()).hexdigest(),
    }


def new_run(label: str) -> Path:
    path = lib.ROOT / ".lake" / "regions" / f"{time.strftime('%Y%m%d-%H%M%S')}-{label}"
    path.mkdir(parents=True, exist_ok=False)
    return path


def write(run: Path, record: dict):
    with open(run / "results.jsonl", "a", encoding="utf8", newline="\n") as f:
        f.write(json.dumps(record, sort_keys=True) + "\n")


def audit():
    """Check the fixture bytes and the lossless grouping of each family."""
    for line in (lib.FIXTURES / "MANIFEST.sha256").read_text().splitlines():
        want, name = line.split()
        if hashlib.sha256((lib.FIXTURES / name).read_bytes()).hexdigest() != want:
            sys.exit(f"{name} differs from the manifest")
    for name in ("prepare_inputs", "audit_masks", "slider_probe"):
        subprocess.run([sys.executable, str(lib.FIXTURES / f"{name}.py")], cwd=lib.ROOT, check=True)
    for family in FAMILIES:
        rows = lib.read_tree(family, "Black")
        assert all(lib.code(lib.decode(k)) == k for k in rows), family
        digest = hashlib.sha256("".join(
            f"{family}\tblack\t{k}\t{v}\n" for k, v in sorted(rows.items())).encode()).hexdigest()
        print(f"{family} {len(rows)} keys decode and encode unchanged {digest}")


# ------------------------------------------------------------ evaluation

def attempt(row: dict, method: str, plies: int, seconds: float) -> dict:
    m = METHODS[method]
    search = baseline.Search(m["exits"]())
    start = time.perf_counter()
    try:
        rows = search.solve(lib.target(row), plies, start + seconds)
        status = "found" if rows is not None else "horizon" if search.horizon else "refuted"
    except baseline.OutOfTime:
        rows, status = None, "timeout"
    return dict(id=row["id"], plies=plies, status=status, nodes=search.nodes,
                seconds=round(time.perf_counter() - start, 3), rows=rows,
                leaves=list(search.leaves.values()) if rows is not None else [],
                exits=sorted(search.used) if rows is not None else [])


def cell_source(leaves: list[str]) -> str:
    """The cells behind the leaves of a search, checked one at a time."""
    import chess
    ending = cells_.PawnEndings()
    leaves = [b for b in map(chess.Board, leaves) if not baseline.lone_king(b)]
    rows = ending.certificate(leaves)
    text = lib.tree_source(rows, "Cells.cellOK root .black", chunk=1)
    return "namespace CellPart\n" + text + "end CellPart\n\ndef cells : Tree := CellPart.root\n" \
        "theorem cells_ok : Cells.check .black cells = true := CellPart.root_ok\n"


def proof_module(row: dict, rows: dict[int, int], method: str, leaves: list[str]) -> str:
    m = METHODS[method]
    header = "\n".join(f"import {i}" for i in m["imports"])
    body = lib.tree_source(sorted(rows.items()), f"Tree.upperEntry .black ({m['rule']}) root")
    return f"""{header}

/-! Generated by `tools/region_bench.py` for target `{row['id']}`. -/

namespace Scored
open SolveChess SolveChess.Bounds SolveChess.Frozen SolveChess.Replay SolveChess.Regions
{lib.input_source(row)}
{cell_source(leaves) if method == "cells" else ""}
{body}
def bound : Upper := root.upper ({m['rule']})

theorem bound_ok (p : Position) : UpperOK noKeys .black bound p :=
  Tree.upper_ok ({m['rule_ok']}) ({m['respects']}) root_ok p

theorem start_ok : startOK bound (endOf line).position (endOf line).halfMoveClock = true := by
  decide +kernel

/-- White never loses from the target with its exact history. -/
theorem holds : ForcesAtLeastDraw .white (whitePlay bound (endOf line)) (endOf line) :=
  white_holds bound_ok start_ok

/-- info: 'Scored.bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bound
/-- info: 'Scored.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms holds
/-- info: 'Scored.reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reached

end Scored
"""


def module_name(ident: str) -> str:
    return "Target_" + ident.replace("-", "_")


def evaluate(name: str, split: str, method: str, workers: int, scale: float,
             expect: int = 0) -> Path:
    rows = {r["id"]: r for r in lib.load(name, split)}
    budget, replay_budget = SEARCH[split] * scale, REPLAY[split] * scale
    run = new_run(f"{name}-{split}-{method}")
    write(run, dict(kind="run", set=name, split=split, method=method, workers=workers,
                    search_seconds=budget, replay_seconds=replay_budget, **facts()))
    start = time.perf_counter()
    state = {i: dict(status="open", plies=0, nodes=0, seconds=0.0, rows=None) for i in rows}
    refuted = {}
    with ProcessPoolExecutor(workers) as pool:
        for plies in range(1, 7):
            todo = [i for i in rows if state[i]["rows"] is None and i not in refuted]
            left = budget - (time.perf_counter() - start)
            if not todo or left <= 0:
                break
            share = left * workers / len(todo) / (7 - plies if plies < 6 else 1)
            jobs = [pool.submit(attempt, rows[i], method, plies, share) for i in todo]
            for job in as_completed(jobs):
                r = job.result()
                s = state[r["id"]]
                s["nodes"] += r["nodes"]
                s["seconds"] = round(s["seconds"] + r["seconds"], 3)
                if r["status"] == "found":
                    s.update(rows=r["rows"], plies=plies, exits=r["exits"], leaves=r["leaves"])
                elif r["status"] == "refuted":
                    refuted[r["id"]] = plies
                elif r["status"] == "horizon":
                    s["plies"] = plies
                else:
                    s["status"] = "timeout"
    searched = time.perf_counter() - start
    source = run / "source"
    source.mkdir()
    found = [i for i in rows if state[i]["rows"] is not None]
    for i in found:
        (source / f"{module_name(i)}.lean").write_text(
            proof_module(rows[i], state[i]["rows"], method, state[i]["leaves"]), encoding="utf8", newline="\n")
    report = None
    if found:
        report = lib.replay([module_name(i) for i in found], [source], run / "out", workers,
                            replay_budget, keep_going=True)
    for i in rows:
        s = state[i]
        entries = s.pop("rows")
        s["leaves"] = len(s.pop("leaves", []))
        if entries is not None:
            name_i = module_name(i)
            s["status"] = ("proved" if name_i in report["done"] else
                           "invalid" if name_i in report["failed"] else report["status"])
            s.update(entries=len(entries), log=f"out/{name_i}.log")
        if i in refuted:
            # A complete search lost every line. Without a proof it stays open.
            s.update(status="open", unproved_loss_within=refuted[i])
        write(run, dict(kind="target", id=i, set=name, split=split, method=method, **s))
    solved = sum(state[i]["status"] == "proved" for i in rows)
    summary = dict(kind="summary", proved=solved, targets=len(rows), searched=round(searched, 1),
                   possible_losses=len(refuted),
                   replay={k: v for k, v in (report or {}).items() if k not in ("done", "failed")})
    write(run, summary)
    print(f"{name} {split} {method}: {solved} of {len(rows)} proved, "
          f"{len(refuted)} searches lost every line, {searched:.0f} s of search")
    print(run)
    if solved < expect:
        sys.exit(f"Expected at least {expect} proofs. See the logs of the run.")
    return run


# --------------------------------------------------------------- scoring

def outcomes(path: Path) -> dict[str, dict]:
    found = {}
    for line in path.read_text("utf8").splitlines():
        r = json.loads(line)
        if r["kind"] != "target":
            continue
        if r["id"] in found:
            raise ValueError(f"{r['id']} is scored twice")
        if r["status"] not in STATUSES:
            raise ValueError(f"unknown status {r['status']}")
        found[r["id"]] = r
    return found


def score(base: dict[str, dict], candidate: dict[str, dict]) -> dict:
    if base.keys() != candidate.keys():
        raise ValueError("the runs cover different targets")
    b = {i for i, r in base.items() if r["status"] == "proved"}
    m = {i for i, r in candidate.items() if r["status"] == "proved"}
    lost = {i for r in (base, candidate) for i, x in r.items() if x["status"] == "opposite_proved"}
    if lost & (b | m):
        raise ValueError(f"opposite results for {sorted(lost & (b | m))}")
    return dict(gained=sorted(m - b), lost=sorted(b - m), net=len(m - b) - len(b - m),
                baseline=len(b), candidate=len(m), targets=len(base),
                signal="none" if not b and not m else "some")


def selftest():
    make = lambda **s: {i: dict(status=x) for i, x in s.items()}
    base = make(a="proved", b="open", c="timeout", d="proved")
    r = score(base, make(a="open", b="proved", c="proved", d="proved"))
    assert (r["gained"], r["lost"], r["net"]) == (["b", "c"], ["a"], 1), r
    assert score(make(a="open"), make(a="timeout"))["signal"] == "none"
    for bad in (make(a="proved"), make(a="opposite_proved", b="open", c="open", d="open")):
        try:
            score(base, bad)
        except ValueError:
            continue
        raise AssertionError("accepted a bad comparison")
    twice = lib.ROOT / ".lake" / "regions-selftest.jsonl"
    twice.parent.mkdir(exist_ok=True)
    twice.write_text('{"kind":"target","id":"a","status":"open"}\n' * 2)
    try:
        outcomes(twice)
        raise AssertionError("accepted a repeated target")
    except ValueError:
        pass
    finally:
        twice.unlink()
    # The search finds a stalemate, keeps a perpetual, and loses a mate.
    import chess
    for fen, plies, want in [
        ("7k/8/8/8/8/2q5/8/K7 w - - 0 1", 6, False),
        ("7k/p4Q2/P7/8/8/8/8/2K5 b - - 0 1", 0, True),
        ("6k1/6p1/5p2/8/8/8/rr6/4Q1K1 w - - 0 1", 5, True),
    ]:
        rows = baseline.Search().solve(chess.Board(fen), plies, time.perf_counter() + 30)
        assert (rows is not None) == want, (fen, rows)
    print("selftest passed")


# --------------------------------------------------------------- replays

STARTS = {
    "TwoPawn": ["e1 .white .king", "d2 .white .pawn", "e8 .black .king", "d7 .black .pawn"],
    "Adjacent": ["e1 .white .king", "d2 .white .pawn", "e8 .black .king", "e7 .black .pawn"],
    "FourPawn": ["e1 .white .king", "d2 .white .pawn", "e2 .white .pawn", "e8 .black .king",
                 "d7 .black .pawn", "e7 .black .pawn"],
}


def family_modules(family: str, method: str, mode: str, prefix: str) -> tuple[dict, dict]:
    """The proof modules of one method for White's defense of a family."""
    import cells
    if method == "cells":
        found, info = cells.propose(family, mode)
        rows, entry, chunk, per_check = found.rows(), "cellOK root .black", 1, 24
        uses, opens = ["SolveChess.Cells.Sound"], "SolveChess.Cells "
        bound = "Cells.bound .black (loneKing .black) root"
        test = "checkStart .black (loneKing .black) root start 0"
        proof = "defends root_ok (startAt clock)"
        shape = "Cells.checkStart .black (loneKing .black) root start"
    else:
        # The same positions one by one, through the faster explicit test.
        found, info = cells.propose(family, mode)
        rows = [(k, 0) for k in cells.positions(found)]
        info["entries"] = len(rows)
        entry, chunk, per_check = "Regions.Quick.entry .black root", 7, 512
        uses, opens = ["SolveChess.Regions.Quick"], ""
        bound = "root.upper (loneKing .black)"
        proof = "Regions.white_holds (Regions.Quick.upper_ok root_ok) (startAt clock)"
        shape = "Regions.startOK bound start"
    board = "Board.empty"
    for p in STARTS[family]:
        s, c, k = p.split()
        board = f"({board}.set {s} (some ⟨{c}, {k}⟩))"
    final = f"""def start : Position :=
  ⟨{board}, .white, .none, none⟩

def bound : Upper := {bound}

theorem start_ok : {shape} 0 = true := by decide +kernel

theorem startAt (clock : Nat) : {shape} clock = true := by
  have h := start_ok
  simp only [{shape.split()[0]}, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨Nat.le_trans h.1 (Nat.zero_le _), h.2⟩

/-- White never loses from the start, at any clock and after any history. -/
theorem white_holds (clock : Nat) (history : List PositionKey) :
    ForcesAtLeastDraw .white (defend noKeys .black bound (claimLimit ⟨start, clock, history⟩))
      ⟨start, clock, history⟩ :=
  {proof}

/-- info: '{prefix}.bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bound

/-- info: '{prefix}.white_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms white_holds
"""
    opens = "SolveChess " + opens + "SolveChess.Bounds SolveChess.Frozen SolveChess.Replay " \
        "SolveChess.Square"
    return lib.shards(rows, prefix, uses, opens, entry, chunk, per_check, final), info


def save(modules: dict[str, str], root: Path):
    for name, text in modules.items():
        path = root / (name.replace(".", "/") + ".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf8", newline="\n")


def replay(family: str, method: str, mode: str, workers: int, seconds: float) -> Path:
    label = method if method == "explicit" else f"{method}-{mode}"
    run = new_run(f"replay-{family}-{label}")
    info, proposal, roots = {}, 0.0, [lib.ROOT]
    if method == "explicit":
        top = f"Certs.Regions.Explicit.{family}"
    else:
        top = f"Proof.{family}"
        start = time.perf_counter()
        modules, info = family_modules(family, method, mode, top)
        proposal = round(time.perf_counter() - start, 2)
        save(modules, run / "source")
        roots = [run / "source"]
    result = lib.replay([top], roots, run / "out", workers, seconds)
    write(run, dict(kind="replay", family=family, method=method, mode=mode, proposal=info,
                    proposal_seconds=proposal, theorem=f"{top}.white_holds", **facts(), **result))
    gib = lambda n: "n/a" if n is None else f"{n / lib.GIB:.2f} GiB"
    print(f"{family} {label}: {result['status']} in {result['wall_seconds']} s "
          f"({result['cpu_seconds']} s CPU), found in {proposal} s, "
          f"{result['source_bytes']:,} source bytes, peak resident "
          f"{gib(result['peak_resident_bytes'])}, private {gib(result['peak_private_bytes'])}, "
          f"{info}")
    if result["detail"] or result["failed"]:
        print(result["detail"], result["failed"])
    print(run)
    return run


def export(family: str):
    """Write the proof found from the start alone to Certs/Regions/Cells."""
    prefix = f"Certs.Regions.Cells.{family}"
    folder = lib.ROOT / prefix.replace(".", "/")
    for old in folder.glob("*.lean"):
        if "Generated by `tools/region_bench.py`" not in old.read_text("utf8"):
            sys.exit(f"{old} was not written by an export")
        old.unlink()
    modules, info = family_modules(family, "cells", "solve", prefix)
    save(modules, lib.ROOT)
    print(family, info)


def main():
    p = argparse.ArgumentParser(description=__doc__,
                                formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest="command", required=True)
    sub.add_parser("audit")
    sub.add_parser("selftest")
    r = sub.add_parser("replay")
    r.add_argument("--family", choices=FAMILIES, required=True)
    r.add_argument("--method", choices=("explicit", "quick", "cells"), default="explicit",
                   help="stored proof, the same with a faster test, or cells")
    r.add_argument("--mode", choices=("pack", "prune", "solve"), default="pack",
                   help="same positions, new replies, or found from the start alone")
    r.add_argument("--fresh", action="store_true", help="always the case, accepted for clarity")
    r.add_argument("--seconds", type=float, default=90 * 60)
    e = sub.add_parser("evaluate")
    e.add_argument("--set", choices=("opening", "endings", "sample"), required=True)
    e.add_argument("--split", choices=("dev", "test"), required=True)
    e.add_argument("--method", choices=sorted(METHODS), required=True)
    e.add_argument("--expect", type=int, default=0, help="fail if fewer targets are proved")
    e.add_argument("--scale", type=float, default=1.0, help="fraction of the budget, for pilots")
    for x in (r, e):
        x.add_argument("--workers", type=int, default=4)
    x = sub.add_parser("export")
    x.add_argument("--family", choices=FAMILIES, required=True)
    s = sub.add_parser("score")
    s.add_argument("baseline", type=Path)
    s.add_argument("candidate", type=Path)
    a = p.parse_args()
    if a.command == "audit":
        audit()
    elif a.command == "selftest":
        selftest()
    elif a.command == "replay":
        replay(a.family, a.method, a.mode, a.workers, a.seconds)
    elif a.command == "export":
        export(a.family)
    elif a.command == "evaluate":
        evaluate(a.set, a.split, a.method, a.workers, a.scale, a.expect)
    else:
        print(json.dumps(score(outcomes(a.baseline), outcomes(a.candidate)), indent=2))


if __name__ == "__main__":
    main()

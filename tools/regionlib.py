"""Shared parts of the region experiments. Nothing here is trusted.

Every result is a Lean module, and a target counts only when Lean's kernel
accepts it. Mistakes here cost time or lose a result.
"""
from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import time
from pathlib import Path

import chess
import psutil

ROOT = Path(__file__).resolve().parent.parent
FIXTURES = ROOT / "benchmarks" / "regions"
GIB = 1 << 30


# ---------------------------------------------------------------- positions

DIGITS = {s: i for i, s in enumerate(".KQRBNPkqrbnp")}


def code(b: chess.Board) -> int:
    """`Replay.code`: the board in base 16 above twelve bits of flags."""
    rights = b.clean_castling_rights()
    flags = (bool(rights & chess.BB_H1) + 2 * bool(rights & chess.BB_A1) +
             4 * bool(rights & chess.BB_H8) + 8 * bool(rights & chess.BB_A8))
    ep = 1 + b.ep_square if b.ep_square is not None and b.has_legal_en_passant() else 0
    n = int(b.turn == chess.BLACK) + 2 * flags + 32 * ep
    for square, piece in b.piece_map().items():
        n += DIGITS[piece.symbol()] << (12 + 4 * square)
    return n


def decode(n: int) -> chess.Board:
    b = chess.Board(None)
    b.turn = not n & 1
    for square in chess.SQUARES:
        d = n >> (12 + 4 * square) & 15
        if d:
            b.set_piece_at(square, chess.Piece.from_symbol(".KQRBNPkqrbnp"[d]))
    flags = n >> 1 & 15
    for bit, corner in enumerate((chess.BB_H1, chess.BB_A1, chess.BB_H8, chess.BB_A8)):
        if flags >> bit & 1:
            b.castling_rights |= corner
    if n >> 5 & 127:
        b.ep_square = (n >> 5 & 127) - 1
    return b


def pack(uci: str) -> int:
    m = chess.Move.from_uci(uci)
    kind = {None: 0, chess.QUEEN: 1, chess.ROOK: 2, chess.BISHOP: 3, chess.KNIGHT: 4}[m.promotion]
    return m.from_square + 64 * m.to_square + 4096 * kind


# Easy targets that show a proof passing through every stage. They are never scored.
SAMPLE = [
    # White takes the bishop on e4 and has to hold the pawn ending.
    dict(id="needs-a-pawn-ending", split="dev",
         prefix=(
                "b1a3 g7g5 a3c4 b8c6 g2g3 e7e5 g1f3 f8b4 f3g5 d8g5 c4e5 b4c5 e5c6 g5g3 "
                "c6a7 a8a7 f2g3 a7a2 a1a2 c5b6 h2h3 c7c6 a2a5 b6d8 d2d3 d8a5 b2b4 h7h5 "
                "b4a5 h8h6 c1h6 g8h6 a5a6 b7a6 g3g4 h5g4 h1h2 g4h3 f1h3 a6a5 h3d7 e8d7 "
                "h2h6 c6c5 h6h1 c8b7 d1a1 b7h1 a1a5 d7e7 a5c5 e7d7 c5b5 d7d6 b5d7 d6d7 "
                "e1f2 d7c7 f2f1 c7d6 f1f2 d6c6 f2e3 c6b6 e3f4 b6b5 e2e4 h1e4"),
         witness=(
                "c2c3 f7f6 c3c4 b5a4 c4c5 e4d5 f4g4 d5e6 g4h4 e6c8 h4h5 c8g4 h5g4 a4b5 "
                "d3d4 f6f5 g4f3 b5b4 f3f4 b4a5 f4e5 a5b4 e5f6 b4b3 f6f5 b3b2 f5f6 b2b1 "
                "f6e7 b1a1 e7e8 a1b1 e8f8 b1c1 f8g7 c1d1 g7f6 d1d2 f6f5 d2c3 f5f4 c3d3 "
                "c5c6 d3d2 f4g3 d2c3 g3h2 c3d2 d4d5 d2c3 h2g2 c3d2 g2h3 d2d3 h3g4 d3e2 "
                "g4h3 e2d3 h3g3 d3e4 g3g4 e4d4 g4h3 d4c3 h3h4 c3c4 h4h3 c4d3 c6c7 d3c4 "
                "h3g3 c4b5 c7c8q b5b6 c8b8 b6a5 g3f4 a5a4 f4f3 a4a3 b8b4 a3a2 b4e7 a2b1 "
                "e7f8 b1c2 f8f5 c2b3 f5d3 b3a4 d3d1 a4b4 f3e2 b4c5 d1c1 c5d5 c1h1 d5e6 "
                "h1h2 e6f7 h2f4 f7e6 f4d6 e6f7 e2e3 f7e8 d6g6 e8e7 g6g5 e7e8 g5b5 e8f7 "
                "b5d5 f7f8 d5d6 f8g8 d6g3 g8f8 g3f4 f8g7 f4d4 g7h7 d4e4 h7g8 e4g6 g8h8 "
                "g6c2 h8g8 c2c4 g8h7 c4g4 h7h8 e3f2 h8h7 g4f5 h7h8 f5f8 h8h7 f2f3 h7g6 "
                "f8g8 g6h6 f3f4 h6h5 g8d5 h5h6 f4f5 h6h7 d5f7 h7h8 f7e8 h8h7 e8h5 h7g7 "
                "h5f7 g7h6 f7b7 h6h5 b7h7")),
    dict(id="mate-in-one", split="dev", prefix="e2e4 f7f6 d2d4 g7g5", witness="d1h5"),
    dict(id="mate-after-any-reply", split="dev", prefix="e2e4 e7e5 d1h5 b8c6 f1c4 g8f6",
         witness="h5f7"),
    dict(id="no-short-defense", split="dev", prefix="e2e4", witness="f7f6 d2d4 g7g5 d1h5"),
]


def load(name: str, split: str) -> list[dict]:
    if name == "sample":
        return sorted((r for r in SAMPLE if r["split"] == split), key=lambda r: r["id"])
    rows = [json.loads(s) for s in (FIXTURES / f"{name}.jsonl").read_text("utf8").splitlines()]
    return sorted((r for r in rows if r["split"] == split), key=lambda r: r["id"])


def target(row: dict) -> chess.Board:
    b = chess.Board()
    for word in row["prefix"].split():
        b.push_uci(word)
    return b


def read_tree(family: str, attacker: str) -> dict[int, int]:
    """The rows of a checked-in certificate, in key order."""
    import sys
    sys.path.insert(0, str(FIXTURES))
    from audit_masks import tree
    here = os.getcwd()
    os.chdir(ROOT)
    try:
        return tree(family, attacker)
    finally:
        os.chdir(here)


# ------------------------------------------------------------ Lean modules

def tree_source(rows: list[tuple[int, int]], entry: str, chunk: int = 7) -> str:
    """A balanced `Replay.Tree` and one theorem for each small subtree."""
    out: list[str] = []
    proofs: list[str] = []

    def term(r):
        if not r:
            return ".leaf"
        m = len(r) // 2
        return f"(.node {term(r[:m])} {r[m][0]} {r[m][1]} {term(r[m + 1:])})"

    def build(r) -> str:
        name = f"t{len(out)}"
        if len(r) <= chunk:
            out.append(f"def {name} : Tree := {term(r)}")
            proofs.append(f"theorem {name}_ok : {name}.all entry = true := by decide +kernel")
            return name
        m = len(r) // 2
        left, right = build(r[:m]), build(r[m + 1:])
        name = f"t{len(out)}"
        out.append(f"def {name} : Tree := .node {left} {r[m][0]} {r[m][1]} {right}")
        proofs.append(f"theorem {name}_ok : {name}.all entry = true :=\n"
                      f"  Tree.all_node {left}_ok (by decide +kernel) {right}_ok")
        return name

    top = build(sorted(rows))
    return "\n".join(out + [f"def root : Tree := {top}",
                            f"def entry : Nat → Nat → Bool := {entry}"] + proofs +
                     [f"theorem root_ok : root.all entry = true := {top}_ok", ""])


def shards(rows: list[tuple[int, int]], prefix: str, imports: list[str], opens: str, entry: str,
           chunk: int, per_check: int, final: str, per_data: int = 400) -> dict[str, str]:
    """A certificate split into data modules, check modules and a last join.

    `chunk` entries share a theorem and `per_check` entries share a module.
    """
    head = "/-! Generated by `tools/region_bench.py`. Do not edit. -/\n\n"
    trees: list[str] = []    # definitions of the leaves
    nodes: list[str] = []    # definitions of the joins
    items: list[tuple[int, str]] = []  # entries checked and the theorem that does it
    joins: list[str] = []

    def number(n):
        return str(n) if n < 1 << 64 else hex(n)

    def term(r):
        if not r:
            return ".leaf"
        m = len(r) // 2
        return f"(.node {term(r[:m])} {number(r[m][0])} {number(r[m][1])} {term(r[m + 1:])})"

    def build(r) -> str:
        if len(r) <= chunk:
            name = f"s{len(trees)}"
            trees.append(f"def {name} : Tree := {term(r)}\n")
            items.append((len(r), f"theorem {name}_ok : {name}.all entry = true := "
                                  "by decide +kernel\n"))
            return name
        m = len(r) // 2
        left, right = build(r[:m]), build(r[m + 1:])
        k, v = number(r[m][0]), number(r[m][1])
        name = f"n{len(nodes)}"
        nodes.append(f"def {name} : Tree := .node {left} {k} {v} {right}\n")
        items.append((1, f"theorem {name}_at : entry {k} {v} = true := by decide +kernel\n"))
        joins.append(f"theorem {name}_ok : {name}.all entry = true :=\n"
                     f"  Tree.all_node {left}_ok {name}_at {right}_ok\n")
        return name

    def module(uses, body, data=False, opens=opens):
        option = ("set_option compiler.extract_closed false\n\n" if data else
                  "set_option maxHeartbeats 0\nset_option Elab.async false\n\n")
        return ("".join(f"import {u}\n" for u in uses) + "\n" + head +
                f"namespace {prefix}\nopen {opens}\n\n" + option + body + f"\nend {prefix}\n")

    top = build(sorted(rows))
    out: dict[str, str] = {}
    data = []
    for i in range(0, len(trees), per_data):
        data.append(f"{prefix}.D{len(data)}")
        out[data[-1]] = module(["SolveChess.Replay"], "".join(trees[i:i + per_data]), True,
                               "SolveChess SolveChess.Replay")
    out[f"{prefix}.Data"] = module(
        imports + data, "".join(nodes) + f"\ndef root : Tree := {top}\n\n"
        f"def entry : Nat → Nat → Bool := {entry}\n", True)
    checks, group, size = [], [], 0
    for n, text in items + [(per_check, "")]:
        if text:
            group.append(text)
        size += n
        if size >= per_check and group:
            checks.append(f"{prefix}.C{len(checks)}")
            out[checks[-1]] = module([f"{prefix}.Data"], "".join(group))
            group, size = [], 0
    out[prefix] = module(checks, "".join(joins) +
                         f"\ntheorem root_ok : root.all entry = true := {top}_ok\n\n" + final)
    return out


def moves_term(line: str) -> str:
    return "[" + ", ".join(str(pack(w)) for w in line.split()) + "].map unpackMove"


def input_source(row: dict) -> str:
    """The exact history of a target, certified by the kernel."""
    clock = target(row).halfmove_clock
    return f"""
def line : List Move := {moves_term(row['prefix'])}
def witness : List Move := {moves_term(row['witness'])}

theorem input_ok : lineOK line witness {clock} = true := by decide +kernel

theorem reached : ReachableState (endOf line) ∧ Ongoing (endOf line) :=
  ⟨(lineOK_sound input_ok).1, (lineOK_sound input_ok).2.1⟩
"""


# ----------------------------------------------------------- fresh replays

class Limit(Exception):
    def __init__(self, status: str, detail: str):
        super().__init__(detail)
        self.status = status


def memory_cap() -> int:
    return int(min(24 * GIB, 0.75 * psutil.virtual_memory().total))


def tree_memory(processes) -> tuple[int, int | None]:
    """Resident and private committed bytes of whole process trees."""
    resident, private = 0, 0
    for root in processes:
        try:
            group = [root, *root.children(recursive=True)]
        except psutil.Error:
            continue
        for p in group:
            try:
                info = p.memory_info()
            except psutil.Error:
                continue
            resident += info.rss
            private += getattr(info, "private", 0) or 0
    return resident, (private if os.name == "nt" else None)


def imports(source: Path) -> list[str]:
    found = []
    for s in source.read_text("utf8").splitlines():
        if m := re.match(r"import (\S+)", s):
            found.append(m[1])
        elif s.strip() and not s.startswith("--"):
            break
    return found


def closure(tops: list[str], roots: list[Path], common=("SolveChess", "Lean", "Init", "Std")):
    """Method-specific modules under the given source roots, with their imports."""
    graph: dict[str, tuple[Path, Path, list[str]]] = {}
    stack = list(tops)
    while stack:
        name = stack.pop()
        if name in graph or name.split(".")[0] in common:
            continue
        for root in roots:
            path = root / (name.replace(".", "/") + ".lean")
            if path.exists():
                deps = imports(path)
                graph[name] = (root, path, deps)
                stack += deps
                break
        else:
            raise FileNotFoundError(name)
    return graph


def lean_environment() -> tuple[str, str]:
    """The compiler and the search path of the prebuilt core library."""
    run = lambda *a: subprocess.run(a, cwd=ROOT, check=True, capture_output=True, text=True).stdout
    env = dict(s.split("=", 1) for s in run("lake", "env").splitlines() if "=" in s)
    prefix = run("lean", "--print-prefix").strip()
    return str(Path(prefix) / "bin" / ("lean.exe" if os.name == "nt" else "lean")), env["LEAN_PATH"]


def replay(tops: list[str], roots: list[Path], out: Path, workers: int, seconds: float,
           keep_going: bool = False) -> dict:
    """Compile the named modules and all they need into a new directory.

    Only the core library is prebuilt. Lean finds nothing compiled earlier,
    because the first search directory holding a package wins and `out` is new.
    """
    out.mkdir(parents=True, exist_ok=False)
    graph = closure(tops, roots)
    lean, core = lean_environment()
    env = {**os.environ, "LEAN_PATH": os.pathsep.join([str(out), core])}
    for package in {name.split(".")[0] for name in graph}:
        (out / package).mkdir(exist_ok=True)
    cap = memory_cap()
    start = time.perf_counter()
    done, failed, cpu = set(), {}, 0.0
    peak_resident, peak_private = 0, 0
    running: dict[str, tuple[psutil.Popen, object]] = {}
    module_seconds = {}
    limit = None

    def stop():
        for p, log in running.values():
            for q in [*p.children(recursive=True), p]:
                try:
                    q.kill()
                except psutil.Error:
                    pass
            p.wait()
            log.close()

    try:
        while len(done) + len(failed) < len(graph):
            for name in graph:
                if len(running) >= workers:
                    break
                if name in done or name in failed or name in running:
                    continue
                deps = [d for d in graph[name][2] if d in graph]
                if any(d in failed for d in deps):
                    failed[name] = "an import failed"
                    continue
                if not all(d in done for d in deps):
                    continue
                if running and psutil.virtual_memory().available < 2 * GIB:
                    break
                root, path, _ = graph[name]
                base = out / name.replace(".", "/")
                base.parent.mkdir(parents=True, exist_ok=True)
                log = open(f"{base}.log", "w+", encoding="utf8")
                running[name] = (psutil.Popen(
                    [lean, "-j1", "-DwarningAsError=true", f"--root={root}", str(path),
                     "-o", f"{base}.olean", "-i", f"{base}.ilean"],
                    cwd=root, env=env, stdout=log, stderr=subprocess.STDOUT), log)
                module_seconds[name] = time.perf_counter()
            resident, private = tree_memory([p for p, _ in running.values()])
            peak_resident = max(peak_resident, resident)
            peak_private = max(peak_private, private or 0)
            if max(resident, private or 0) > cap:
                raise Limit("memory_limit", f"above {cap / GIB:.1f} GiB")
            if time.perf_counter() - start > seconds:
                raise Limit("timeout", f"above {seconds:.0f} s")
            if shutil.disk_usage(out).free < 10 * GIB:
                raise Limit("storage_limit", "less than 10 GiB free")
            for name, (p, log) in list(running.items()):
                try:
                    times = p.cpu_times()
                    p.last_cpu = times.user + times.system
                except psutil.Error:
                    pass
                if p.poll() is None:
                    continue
                cpu += getattr(p, "last_cpu", 0)
                module_seconds[name] = round(time.perf_counter() - module_seconds[name], 2)
                log.seek(0)
                text = log.read()
                log.close()
                del running[name]
                if p.returncode == 0:
                    done.add(name)
                else:
                    failed[name] = text[:2000]
                    if not keep_going:
                        raise Limit("invalid", f"{name}\n{text[:2000]}")
            time.sleep(0.05)
    except Limit as e:
        limit = e
    finally:
        stop()
    size = lambda pattern: sum(f.stat().st_size for f in out.rglob(pattern))
    return {
        "status": limit.status if limit else "failed" if failed else "proved",
        "detail": str(limit) if limit else "",
        "failed": failed, "done": sorted(done) if keep_going else len(done), "modules": len(graph),
        "wall_seconds": round(time.perf_counter() - start, 2), "cpu_seconds": round(cpu, 1),
        "peak_resident_bytes": peak_resident,
        "peak_private_bytes": peak_private if os.name == "nt" else None,
        "source_bytes": sum(len(g[1].read_bytes().replace(b"\r\n", b"\n")) for g in graph.values()),
        "olean_bytes": size("*.olean"), "ilean_bytes": size("*.ilean"), "workers": workers,
    }

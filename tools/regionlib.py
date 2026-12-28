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
    dict(id="mate-in-one", split="dev", prefix="e2e4 f7f6 d2d4 g7g5", witness="d1h5"),
    dict(id="mate-after-any-reply", split="dev", prefix="e2e4 e7e5 d1h5 b8c6 f1c4 g8f6",
         witness="h5f7"),
    # White's king runs from d4 to the corner that the bishop cannot reach.
    dict(id="reaches-the-corner", split="dev",
         prefix=(
                "b2b3 f7f5 c2c4 h7h5 h2h4 h8h7 b1c3 g7g5 h4g5 b7b5 a2a4 b5c4 a4a5 c4b3 "
                "g5g6 g8h6 h1h5 c7c5 d1b3 d8a5 h5f5 a5a1 g1f3 h6f5 g6h7 a1c3 b3b8 c3d2 "
                "c1d2 a8b8 f3d4 f5g3 f2g3 c5d4 d2h6 f8h6 h7h8n b8b2 e2e3 b2g2 f1g2 d4e3 "
                "g2f3 e7e6 f3a8 h6f8 a8e4 d7d5 e4d5 e6d5 h8g6 f8b4 e1f1 c8a6 f1g2 a6f1 "
                "g2f3 b4c5 g6e7 c5e7 f3e3 e7b4 g3g4 b4d2 e3d2 f1h3 d2e2 h3g4 e2f1 d5d4 "
                "f1e1 g4c8 e1d1 e8d8 d1c2 d8c7 c2b3 c7d7 b3c4 a7a5 c4b3 d7d6 b3b2 c8f5 "
                "b2c1 d6e7 c1d1 e7f7 d1d2 f5h3 d2c2 f7g8 c2d3 g8h8 d3d4 h8h7"),
         witness=(
                "d4e3 a5a4 e3d2 h3g2 d2c3 g2h1 c3d3 a4a3 d3e3 h7g7 e3f2 g7f6 f2g1 h1c6 "
                "g1h2 f6g7 h2g3 a3a2 g3f2 a2a1q f2e3 c6d7 e3f3 a1c1 f3f2 c1c5 f2f1 c5d4 "
                "f1g2 d7g4 g2h2 g4d7 h2g2 d7b5 g2g3 d4e3 g3h2 e3c3 h2h1 c3b3 h1g2 b3g3 "
                "g2h1 g3c7 h1g1 c7d7 g1f2 d7d2 f2g1 b5c6 g1f1 g7h6 f1g1 d2b2 g1f1 c6e4 "
                "f1g1 b2g2")),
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

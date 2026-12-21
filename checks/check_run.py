# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Replay the positive checking trees and generate kernel proofs."""

from collections import Counter
from pathlib import Path
import re
import sys


from circuit import exported, moves, render, replay
from close import export, replay as split_proof
from direct import key
from finish import lean, render as render_moves
from lines import flip, split
from overlap import after
from quiet import read, verify


def parse(tokens, escape=False):
    tag = next(tokens)
    if tag in ("back", "mate"):
        return {"end": tag}
    tree = {}
    for _ in range(int(tag)):
        m, d = moves([next(tokens), next(tokens)])
        if m in tree:
            raise ValueError("Repeated escape")
        tree[m] = d, parse(tokens, escape)
    if not tree and not escape:
        raise ValueError("Empty fork")
    return tree


def finite(tree):
    if "end" in tree:
        if tree["end"] != "mate":
            raise ValueError("Return in a forced mate")
        return {}
    return {a: (d, finite(sub)) for a, (d, sub) in tree.items()}


def size(tree):
    return 0 if "end" in tree else sum(1 + size(sub) for _, sub in tree.values())


def proof(tree, pad):
    if size(tree) <= 10:
        return pad + "as_aux_lemma => decide +kernel\n"
    text = pad + "apply CheckRun.fork\n" + pad + "· as_aux_lemma => decide +kernel\n"
    for _, sub in tree.values():
        text += pad + "apply CheckRun.cons\n" + pad + "· as_aux_lemma => decide +kernel\n"
        text += pad + "· " + proof(sub, pad + "  ").lstrip()
    return text + pad + "rfl\n"


def batch(dest, group, plans):
    space = f"SolveChess.Reflect.Split.Develop.CheckRun.Group{group}"
    text = f"""import SolveChess.Reflect.CheckRun

namespace {space}

open Square Circuit

set_option Elab.async false
set_option maxHeartbeats 200000000
set_option maxRecDepth 60000

"""
    names = []
    for i, (line, live, n, tree) in enumerate(plans):
        names.append(f"plan{i}")
        text += f"def plan{i} : Plan :=\n  ⟨{lean(line[0])}, {exported(line[2:])},\n"
        text += f"   {exported(live)}, {n}, {render(tree, '     ')}⟩\n\n"
        text += f"theorem ok{i} : plan{i}.check = true := by\n"
        text += "  apply (Bool.and_eq_true _ _).mpr\n  constructor\n"
        text += "  · as_aux_lemma => decide +kernel\n" + proof(tree, "  ") + "\n"
    text += "def plans := [" + ", ".join(names) + "]\n\n"
    text += "theorem passed : plans.all Plan.check = true := by\n"
    text += "  simp only [plans, List.all_cons, List.all_nil, "
    text += ", ".join(f"ok{i}" for i in range(len(plans))) + ", Bool.and_self]\n\n"
    text += f"end {space}\n"
    (dest / f"Run{group}.lean").write_text(text, encoding="utf-8", newline="\n")


def generate(source, dest):
    dest.mkdir(exist_ok=True)
    for shard in dest.glob("*.lean"):
        if re.fullmatch(r"(?:Run|Threat)[0-9]+\.lean", shard.name):
            shard.unlink()
    stats, mirrored = Counter(), Counter()
    direct, reverse = {}, {}
    roots = set()
    plans, mates = [], []
    for row in source.read_text(encoding="utf-8-sig").splitlines():
        path, first, depth, witness, data = row.split("\t")
        n = int(depth)
        b = after(path)
        if len(b.move_stack) != 9 or key(b) in roots:
            raise ValueError("Invalid or repeated starting key")
        roots.add(key(b))
        b.push_uci(first)
        other = split(b)
        live = moves(witness.split())
        tokens = iter(data.split())
        tree = parse(tokens)
        if next(tokens, None) is not None:
            raise ValueError("Extra edges")
        for board, side, totals, region in [(b, lambda m: m, stats, direct),
                                            (other, flip, mirrored, reverse)]:
            if board.is_game_over(claim_draw=True):
                raise ValueError("Already over")
            route = board.copy()
            for m in live:
                route.push_uci(side(m).uci())
            if not route.is_checkmate():
                raise ValueError("Bad witness of liveness")
            replay(board, tree, set(), n, side, totals, region)
        line = tuple(b.move_stack)
        if "back" not in data:
            forced = finite(tree)
            if verify(b, forced, 0) != n:
                raise ValueError("Wrong mate depth")
            mates.append((line, n, forced))
        plans.append((line, live, n, tree))
    if not plans or not mates or stats != mirrored or len(direct) != len(reverse):
        raise ValueError("Missing plans or asymmetric results")
    for i in range(0, len(plans), 5):
        batch(dest, i // 5, plans[i:i + 5])
    export(mates, dest / "Wins.lean", "LongChecks", "check_run.py")
    print(f"{len(plans)} plans, {len(mates)} forced mates, {len(direct)} protected keys, "
          f"{stats['mate']} mate leaves and {stats['back']} returns per color")


def mating_lines(file, limit):
    roots = read(file)
    entries = {}
    for start, tree in roots.items():
        for a, (d, child) in tree.items():
            path = " ".join(m.uci() for m in (*start, a))
            b = after(path)
            b.push_uci(d.uci())
            split(b)
            n = verify(b, child, int(b.is_check()))
            if n > limit:
                raise ValueError(f"Long threat after {path}")
            entries[path] = (tuple(b.move_stack), n, child)
    return entries


def deep_mates(folder, dest):
    # The escape trees are checked separately by the all-request audit.
    # Only mate is needed to discharge an additional request.
    entries = mating_lines(folder / "deep.txt", 6)
    cases = sorted(entries)
    for i in range(0, len(cases), 2):
        space = f"Deep{i // 2}"
        path = dest / f"{space}.lean"
        export([entries[p] for p in cases[i:i + 2]], path, space, "check_run.py")
    print(f"{len(cases)} additional forced mates")


def threats(folder, dest):
    entries = mating_lines(folder / "threats.txt", 4)
    proofs = {}
    with (folder / "stops.tsv").open(encoding="utf-8-sig") as f:
        for row in f:
            _, path, n, data = row.rstrip().split("\t")
            if path in entries:
                tokens = iter(data.split())
                root = parse(tokens, True)
                if next(tokens, None) is not None:
                    raise ValueError("Trailing moves")
                proofs[path] = n, root
    if proofs.keys() != entries.keys():
        raise ValueError("Missing escapes for a winning threat")
    cases = sorted(entries)
    for start in range(0, len(cases), 6):
        group = cases[start:start+6]
        number = start // 6
        path = dest / f"Threat{number}.lean"
        space = f"Threat{number}"
        export([entries[p] for p in group], path, space, "check_run.py")
        text = "import SolveChess.Reflect.CheckRun\nimport SolveChess.Reflect.Responses\n"
        text += path.read_text(encoding="utf-8")
        text += f"\nnamespace SolveChess.Reflect.Split.Develop.Finish.{space}\n\nopen Square\n\n"
        text += "set_option Elab.async false\nset_option maxHeartbeats 100000000\n"
        text += "set_option maxRecDepth 36000\n\n"
        for i, p in enumerate(group):
            n, root = proofs[p]
            tree = render_moves(root, "    ").replace(".mate", ".fork []")
            text += f"def tree{i} : Block.Tree := {tree}\n\n"
            text += f"theorem result{i} : CheckRun.Threat plan{i} {n} := by\n"
            text += f"  apply CheckRun.threat (t := tree{i})\n"
            text += "  · apply List.all_eq_true.mp passed\n    simp [plans, group0]\n"
            body = split_proof(root, "    ").lstrip()
            body = body.replace("apply fork", "apply CheckRun.stopFork")
            body = body.replace("apply cons", "apply CheckRun.stopCons")
            text += "  · " + body + "  · as_aux_lemma => decide +kernel\n\n"
        text += f"end SolveChess.Reflect.Split.Develop.Finish.{space}\n"
        path.write_text(text, encoding="utf-8", newline="\n")
    print(f"{len(cases)} checking escapes with forced mates using a non-check")


if __name__ == "__main__":
    if sys.argv[1] == "--deep":
        output = Path(sys.argv[2])
        output.mkdir(exist_ok=True)
        for shard in output.glob("*.lean"):
            if re.fullmatch(r"(?:Deep)[0-9]+\.lean", shard.name):
                shard.unlink()
        deep_mates(output.parent, output)
    else:
        plans, output = map(Path, sys.argv[1:])
        generate(plans, output)
        threats(output.parent, output)

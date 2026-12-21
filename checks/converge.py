# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Export one checked table per route with only its group's targets."""

from pathlib import Path
import sys

from direct import key
from overlap import after
from loop_batch import line, move
from threats import collection


def request(row):
    clock, path = row.split("\t")
    first, jump, *tail = path.split()
    if jump != "e7e5":
        raise ValueError("Expected the e-file opening")
    return f"⟨{move(first)}, {line(tail)}, {int(clock)}⟩"


def branch(row, reply, paths):
    body = ",\n      ".join(line(path) for path in sorted(paths))
    return f"⟨{request(row)}, {move(reply)},\n     [{body}]⟩"


def unique_paths(row, paths):
    """A transposition with two arrival clocks needs only the earlier row."""
    p = after(row.split("\t")[1])
    choices = {}
    for path in sorted(paths):
        q = p.copy(stack=False)
        for m in path:
            q.push_uci(m)
        k = key(q)
        if k not in choices or choices[k][0] > q.halfmove_clock:
            choices[k] = (q.halfmove_clock, path)
    return sorted(path for _, path in choices.values())


SPLIT = """
private theorem splitRows {α} {xs : List α} {f : α → Bool} (n : Nat)
    (a : (xs.take n).all f = true) (b : (xs.drop n).all f = true) :
    xs.all f = true := by
  have h := (Bool.and_eq_true _ _).mpr ⟨a,b⟩
  rwa [← List.all_append, List.take_append_drop] at h
"""


def proof(name, sizes):
    # Avoid retaining a large group's reductions in one kernel computation.
    if len(sizes) < 9 and max(sizes) <= 12 and sum(sizes) < 36:
        return "by decide +kernel"
    code = ["by", f"  unfold Group.check {name}", "  apply (Bool.and_eq_true _ _).mpr",
            "  refine ⟨by decide +kernel, ?_⟩",
            "  simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true]"]
    for i, n in enumerate(sizes):
        if i + 1 < len(sizes):
            code.append("  constructor")
        if n <= 12:
            code.append("  · as_aux_lemma => decide +kernel")
            continue
        code += ["  · unfold Branch.check", "    apply (Bool.and_eq_true _ _).mpr",
                 "    refine ⟨by decide +kernel, ?_⟩", "    unfold Responses.check"]
        # Large tables cost more per lookup, even when few moves are legal.
        batch = 3 if n >= 42 else 6
        for _ in range(n // batch):
            code += [f"    apply splitRows {batch}", "    · as_aux_lemma => decide +kernel"]
        code.append("    as_aux_lemma => decide +kernel")
    return "\n".join(code)


def export(folder, multiple=False):
    rows = (folder / "ext.tsv").read_text(encoding="utf-8-sig").splitlines()
    groups = []
    retained = set()
    routes = {}
    for hint in (folder / "plan.txt").read_text(encoding="utf-8-sig").splitlines():
        tag, arg, *tail = hint.split()
        if tag == "keep":
            goal = int(arg)
            if goal in retained:
                raise ValueError("Duplicate target")
            retained.add(goal)
            if not groups or groups[-1][1]:
                groups.append(([], []))
            groups[-1][0].append(goal)
        elif tag == "reply":
            i = int(arg)
            reply, = tail
            if i in routes:
                raise ValueError("Repeated source")
            groups[-1][1].append(i)
            paths = {(reply,)}
            routes[i] = reply, paths
        elif tag == "via":
            words = [reply, arg, *tail]
            for n in range(2, len(words) + 1):
                paths.add(tuple(words[:n]))
        elif tag not in ("line", "hold"):
            raise ValueError("Unexpected hint")

    chunks, names = [], []
    ns = "SolveChess.Reflect.Split.Develop.Converge." + ("Choices" if multiple else "Batch")
    for j, (goals, sources) in enumerate(groups):
        if len(sources) <= len(goals) or (not multiple and len(goals) != 1):
            raise ValueError("Expected more sources than targets")
        if j % 10 == 0:
            chunks.append(["import SolveChess.Reflect.ConvergeBatch", f"namespace {ns}",
                           "open Square", "set_option Elab.async false",
                           "set_option maxHeartbeats 120000000", "set_option maxRecDepth 36000"])
        name = f"group{j}"
        names.append(name)
        clean = [(rows[i], routes[i][0], unique_paths(rows[i], routes[i][1])) for i in sources]
        body = ",\n   ".join(branch(*args) for args in clean)
        targets = ",\n    ".join(request(rows[i]) for i in goals)
        test = proof(name, [len(paths) for _, _, paths in clean])
        if "splitRows" in test and SPLIT not in chunks[-1]:
            chunks[-1].append(SPLIT)
        chunks[-1].append(f"""
def {name} : Group :=
  ⟨[{targets}],
  [{body}]⟩

theorem pass{j} : {name}.check = true := {test}""")
    imports = []
    for j, chunk in enumerate(chunks):
        name = f"Choices{j}" if multiple else f"Routes{j}"
        imports.append(f"import {name}")
        (folder / f"{name}.lean").write_text("\n".join([*chunk, f"\nend {ns}\n"]),
                                              encoding="utf-8", newline="\n")
    members = ",\n  ".join(f"⟨{name}, pass{j}⟩" for j, name in enumerate(names))
    data = "\n".join([*imports, f"\nnamespace {ns}", f"def verified : List Verified :=\n  [{members}]",
                        f"end {ns}\n"])
    if multiple:
        (folder / "Multiple.lean").write_text(data, encoding="utf-8", newline="\n")
    else:
        (folder / "Combined.lean").write_text(data, encoding="utf-8", newline="\n")
        (folder / "Collection.lean").write_text(collection(range(3), range(2)), encoding="utf-8", newline="\n")
    group = "group" if len(groups) == 1 else "groups"
    module = "module" if len(chunks) == 1 else "modules"
    print(f"Exported {len(routes)} sources in {len(groups)} {group} across {len(chunks)} {module}")


if __name__ == "__main__":
    export(Path(sys.argv[1]))

# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Check each strategy in both games and emit a kernel proof for the batch."""

from collections import Counter, defaultdict
from pathlib import Path
import sys

from branches import start
from direct import key
from lines import flip, split
from loop_batch import move
from scripts import play


PAWNS = ("d2d4", "d2d3", "h2h4")


def load(path):
    plans = []
    wins = {p: {} for p in PAWNS}
    for row in path.read_text().splitlines():
        tag, *tail = row.split()
        if tag == "plan":
            if tail != [str(len(plans))]:
                raise ValueError("Expected consecutive plan numbers")
            plans.append({})
        elif tag == "after":
            pawn, attack, turns = tail
            if attack in wins[pawn] or not plans:
                raise ValueError("Duplicate attack or missing plan")
            wins[pawn][attack] = (len(plans) - 1, int(turns))
        else:
            *replies, choice = [tag, *tail]
            if tuple(replies) in plans[-1]:
                raise ValueError("Duplicate instruction")
            plans[-1][tuple(replies)] = choice
    return plans, wins


def opening(pawn):
    return start(f"e2e4 e7e5 e1e2 b8c6 {pawn} f8b4 e2f3 c6d4 f3g4 d7d5 g4g3 d8f6")


def request(board):
    line = " ".join(m.uci() for m in board.move_stack)
    return f"{board.halfmove_clock}\t{line}\n"


def audit(plans, wins, folder):
    used = [set() for _ in plans]
    depths = Counter()
    shared = defaultdict(list)
    paths = []
    sources, pending, duplicates = [], [], []
    for pawn, won in wins.items():
        left = opening(pawn)
        original = left.copy()
        for _ in range(3):
            original.pop()
        sources.append(request(original))
        right = split(left)
        attacks = {m.uci() for m in left.legal_moves}
        if attacks != {flip(m).uci() for m in right.legal_moves} or not attacks >= won.keys():
            raise ValueError("Attack mismatch")
        print(f"{pawn} has {len(attacks)} replies, {len(won)} wins")
        for a in sorted(attacks):
            direct = left.copy()
            direct.push_uci(a)
            other = split(direct)
            if a not in won:
                pair = (key(direct), key(other), direct.halfmove_clock)
                if pair not in shared:
                    pending.append(request(direct))
                else:
                    duplicates.append(request(direct))
                shared[pair].append((pawn, a))
                continue
            i, turns = won[a]
            depths[2 * turns - 1] += 1
            visits = []
            for reflected, board in enumerate((direct, other)):
                seen = set()
                if play(board, plans[i], seen, reflected) != 2 * turns - 1:
                    raise ValueError("Wrong deadline")
                visits.append(seen)
            if visits[0] != visits[1]:
                raise ValueError("Different script branches reached")
            used[i].update(visits[0])
            # Export complete paths for a separate search for returns to the book.
            parents = {h[:-1] for h in visits[0] if h}
            for h in sorted(visits[0] - parents):
                path = [m.uci() for m in direct.move_stack]
                for j, token in enumerate(h):
                    path.extend((plans[i][h[:j]], token))
                paths.append(" ".join([*path, plans[i][h]]))
    if any(seen != plan.keys() for seen, plan in zip(used, plans)):
        raise ValueError("Unused instruction")
    aliases = [v for v in shared.values() if len(v) > 1]
    if aliases != [[("d2d3", "h2h4"), ("h2h4", "d2d3")]] or len(shared) != 23:
        raise ValueError("Unexpected shared position")
    if depths != {1: 24, 3: 8, 5: 30, 9: 3, 11: 1}:
        raise ValueError("Unexpected mate deadlines")
    print(f"{sum(depths.values())} wins, {len(plans)} scripts, {sum(map(len, used))} instructions")
    print(f"{len(paths)} paths, {len(shared)} distinct requests")
    (folder / "sources.tsv").write_text("".join(sources))
    (folder / "pending.tsv").write_text("".join(pending))
    (folder / "attacks.tsv").write_text("".join(pending + duplicates))
    (folder / "paths.txt").write_text("\n".join(paths) + "\n")


def tree(plan, h=()):
    replies = sorted(k[-1] for k in plan if len(k) == len(h) + 1 and k[:-1] == h)
    edges = [f"({move(a)}, {tree(plan, h + (a,))})" for a in replies]
    return f".play {move(plan[h])} [{', '.join(edges)}]"


def emit(plans, wins, folder):
    out = ["""import OneEscape
import SolveChess.Reflect.FollowUp

namespace SolveChess.Reflect.Split.Develop.FollowUp.KingWalk

open Square Converge.KingWalk

set_option maxHeartbeats 180000000
set_option maxRecDepth 36000
set_option Elab.async false
"""]
    for i, plan in enumerate(plans):
        depth = max(map(len, plan)) + 1
        out.append(f"def plan{i} : Program := ⟨{depth}, {tree(plan)}⟩")
    for j, (pawn, won) in enumerate(wins.items()):
        witness = next(a for a, (_, n) in won.items() if n == 1)
        alias = "[(⟨d2,d3,none⟩, 1, ⟨h2,h4,none⟩)]" if j == 2 else "[]"
        out.append(f"def x{j} : Choice := ⟨walk {move(pawn)}, ⟨d8,f6,none⟩, "
                   f"[{move(witness)}, ⟨f6,f4,none⟩], {alias}⟩")
        proofs = []
        items = []
        for a, (i, turns) in sorted(won.items()):
            tag = f"w{j}_{a}"
            items.append(tag)
            proofs.append(tag + "_ok")
            out.append(f"def {tag} : Win := ⟨{move(a)}, {turns}, plan{i}⟩")
            out.append(f"theorem {tag}_ok : {tag}.check x{j} = true := by decide +kernel")
        out.append(f"def row{j} : Case := ⟨x{j}, [{', '.join(items)}]⟩")
        out.append(f"theorem row{j}_ok : row{j}.checked = true := by")
        out.append(f"  simp only [row{j}, Case.checked, List.all_cons, List.all_nil, "
                   "Bool.and_eq_true, and_true]")
        out.append("  exact ⟨" + ", ".join(proofs) + "⟩")
    out.append("""
def rows := [row0, row1, row2]
theorem checked : rows.all Case.checked = true := by
  simp only [rows, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  exact ⟨row0_ok, row1_ok, row2_ok⟩

theorem legal : correct rows = true := by decide +kernel
theorem size :
    rows.map (fun x => x.choice.reply.attacks.length) = [34,28,28] ∧
    rows.map (fun x => x.wins.length) = [25,20,21] ∧
    rows.map (fun x => x.remaining.length) = [9,8,6] ∧
    (rows.flatMap Case.remaining).length = 23 := by decide +kernel
""")
    out.append("end SolveChess.Reflect.Split.Develop.FollowUp.KingWalk")
    (folder / "FollowUpData.lean").write_text("\n".join(out) + "\n", encoding="utf8")


if __name__ == "__main__":
    dest = Path(sys.argv[1])
    plans, wins = load(Path(__file__).with_suffix(".txt"))
    audit(plans, wins, dest)
    emit(plans, wins, dest)

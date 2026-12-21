# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Find an e-file defense, changing earlier replies when exchanges fail."""

import argparse
from collections import Counter
import csv
from pathlib import Path
import sys

import chess

from direct import key
from replies import insert
from sixth import allows_mate
from split import opening, VALUE


PLAN = ("b8c6", "f8b4", "g8f6", "d7d6")
GOALS = {chess.Move.from_uci("d8h4"): "e1", chess.Move.from_uci("c6d4"): "c2"}


def material(board):
    return sum((len(board.pieces(kind, chess.BLACK)) - len(board.pieces(kind, chess.WHITE)))
               * VALUE[kind] for kind in range(1, 6))


def recovers(board, square):
    """Recount material after each legal recapture, including any promotion."""
    if material(board) >= -1:
        return True
    for reply in board.generate_legal_captures(to_mask=chess.BB_SQUARES[square]):
        board.push(reply)
        ok = material(board) >= -1
        board.pop()
        if ok:
            return True
    return False


def balanced(board):
    """Allow a one-pawn deficit after each capture or promotion and recapture."""
    if material(board) < -1:
        return False
    for attack in board.generate_legal_moves():
        if not attack.promotion and not board.is_capture(attack):
            continue
        board.push(attack)
        ok = recovers(board, attack.to_square)
        board.pop()
        if not ok:
            return False
    return True


def choices(board, turn):
    def rank(m):
        gain = VALUE[board.piece_type_at(m.to_square) or 0] - VALUE[board.piece_type_at(m.from_square)]
        if gain >= 2 and turn == 4:
            return -1, -gain
        if m.uci() in PLAN:
            return 0, PLAN.index(m.uci())
        if board.is_capture(m):
            return 1, -gain
        return 2, 0

    for move in GOALS:
        if not board.is_legal(move):
            continue
        board.push(move)
        mate = board.is_checkmate() and chess.square_name(board.king(chess.WHITE)) == GOALS[move]
        board.pop()
        if mate:
            yield move, True
            return
    for move in sorted(board.generate_legal_moves(), key=rank):
        board.push(move)
        good = balanced(board) and not allows_mate(board)
        board.pop()
        if good:
            yield move, False


def search():
    saved = {}
    rejected = Counter()
    mates = Counter()

    def decide(board, turn):
        k = turn, key(board)
        if k in saved:
            return saved[k]
        for move, mate in choices(board, turn):
            board.push(move)
            ok = mate or turn == 4 or covers(board, turn + 1)
            board.pop()
            if ok:
                saved[k] = move, mate
                return saved[k]
            rejected[turn] += 1
        saved[k] = None
        return None

    def covers(board, turn):
        for move in board.generate_legal_moves():
            board.push(move)
            reply = decide(board, turn)
            board.pop()
            if not reply:
                return False
        return True

    layer = opening("e")
    home = {}
    certificates = {}
    for turn in range(2, 5):
        attacks = {}
        for board, line in layer.values():
            insert(home, board, line)
            for move in board.generate_legal_moves():
                board.push(move)
                insert(attacks, board, line + (move,))
                board.pop()
        layer = {}
        for board, line in attacks.values():
            result = decide(board, turn)
            if not result:
                raise ValueError(f"No reply after {line}")
            move, mate = result
            if mate:
                mates[turn, str(move)] += 1
                certificates[key(board)] = (line, move)
            else:
                board.push(move)
                insert(layer, board, line + (move,))
        print(f"Turn {turn}, {len(attacks)} attacks and {len(layer)} successors", file=sys.stderr)
    for k in home.keys() & layer.keys():
        if layer[k][0].halfmove_clock >= home[k][0].halfmove_clock:
            del layer[k]
    print(f"Revised {sum(rejected.values())} replies, found {sum(mates.values())} mates, "
          f"{len(home)} internal rows and {len(layer)} exits", file=sys.stderr)
    if (len(home), len(layer), len(certificates)) != (3316, 27824, 149):
        raise ValueError("Unexpected e-file coverage")
    return home, layer, certificates


def export(cases, path):
    """Export the exact prefixes and the two squares for the mate test."""
    def move(m):
        if m.promotion:
            raise ValueError("Unexpected promotion")
        return "⟨" + m.uci()[:2] + "," + m.uci()[2:] + ",none⟩"

    rows = []
    for line, finish in cases.values():
        first, jump, *tail = line
        if jump.uci() != "e7e5":
            raise ValueError("Expected the e-file opening")
        moves = ",".join(map(move, tail))
        rows.append(f"  ⟨{move(first)}, [{moves}], {move(finish)}, {GOALS[finish]}⟩")
    groups = ["[\n" + ",\n".join(rows[i:i+3]) + "]" for i in range(0, len(rows), 3)]
    text = """import SolveChess.Reflect.Line

/-! # Mating replies found by checks/develop.py -/

namespace SolveChess.Reflect.Split.Develop

open Square

def batches : List (List Line) := [
""" + ",\n".join(groups) + """]

def lines := batches.flatten

set_option Elab.async false
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

private theorem batch {g : List Line} {gs : List (List Line)}
    (head : g.all lineOK = true) (tail : gs.all (fun r => r.all lineOK) = true) :
    (g :: gs).all (fun r => r.all lineOK) = true :=
  (Bool.and_eq_true _ _).mpr ⟨head, tail⟩

theorem passed : ∀ x ∈ lines, lineOK x = true := by
  have all : batches.all (fun g => g.all lineOK) = true := by
    unfold batches
    repeat' first | apply batch | as_aux_lemma => decide +kernel
  intro x mem
  obtain ⟨g, group, here⟩ := List.mem_flatten.mp mem
  exact List.all_eq_true.mp (List.all_eq_true.mp all g group) x here

theorem count : lines.length = 149 := by decide +kernel

end SolveChess.Reflect.Split.Develop
"""
    path.write_text(text, encoding="utf-8", newline="\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, help="also write the mating lines for kernel replay")
    args = parser.parse_args()
    home, exits, certificates = search()
    if args.lean:
        export(certificates, args.lean)
    out = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    for kind, rows in [("home", home), ("exit", exits)]:
        for board, line in rows.values():
            out.writerow(["White", kind, board.halfmove_clock, " ".join(m.uci() for m in line)])


if __name__ == "__main__":
    main()

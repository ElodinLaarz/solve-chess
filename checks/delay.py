"""Audit both histories, export the Lean examples and build the replacement requests."""

from pathlib import Path
import sys
import chess
from direct import key
from lines import flip, split
from loop_batch import line, move
from overlap import after


def paths(s):
    return "[" + ",\n   ".join(line(p.split()) for p in s.split("\t")) + "]"


def export(i, row, first, last):
    n, ms, d, a, q = row.split("\t")
    u, jump, *tail = ms.split()
    if jump != "e7e5" or n != "0":
        raise ValueError("Bad starting line")
    ns = f"SolveChess.Reflect.Split.Promotion.Example{i}"
    return f"""import SolveChess.Reflect.Delay

namespace {ns}

open Square Horizon

set_option maxHeartbeats 180000000
set_option maxRecDepth 36000
set_option Elab.async false

def direct := directLine 4 {move(u)} {line(tail)}
def other := splitLine 4 {move(u)} {line(tail)}
def delay : Move := {move(d)}
def recapture : Move := {move(a)}
def now : List (List Move) := {paths(first)}
def later : List (List Move) := {paths(last)}

private theorem blackFirst : fast (some delay) .black ⟨g7,h8,{q}⟩ direct now = true := by
  checkPromotion

private theorem blackLast : fast none .black ⟨g7,h8,{q}⟩ (direct ++ [delay,recapture]) later = true := by
  checkPromotion

private theorem whiteFirst : fast (some (move delay)) .white ⟨g2,h1,sq {q}⟩ other
    (now.map (List.map move)) = true := by
  checkPromotion

private theorem whiteLast : fast none .white ⟨g2,h1,sq {q}⟩
    (other ++ [move delay, move recapture]) (later.map (List.map move)) = true := by
  checkPromotion

theorem black : Delayed .black ⟨g7,h8,{q}⟩ direct delay recapture :=
  delayed (paths := now) (next := later)
    (fast_ok blackFirst) (by decide +kernel) (fast_ok blackLast)

theorem white : Delayed .white ⟨g2,h1,sq {q}⟩ other (move delay) (move recapture) :=
  delayed (paths := now.map (List.map move)) (next := later.map (List.map move))
    (fast_ok whiteFirst) (by decide +kernel) (fast_ok whiteLast)

/-- info: '{ns}.black' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms black

/-- info: '{ns}.white' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms white

end {ns}
"""


def audit(b, delay, recapture, pawn, rook, queen):
    """Check the unique delay and all four promotion captures in this order."""
    us = not b.turn
    if b.halfmove_clock or b.can_claim_draw() or b.is_game_over():
        raise ValueError("Invalid start")
    if (delay not in b.legal_moves or not b.is_capture(delay) or not b.gives_check(delay)):
        raise ValueError("Expected a checking capture")
    counts = []
    for late in (False, True):
        covered = 0
        for m in b.legal_moves:
            b.push(m)
            if not late and m == delay:
                if any(a.promotion for a in b.legal_moves):
                    raise ValueError("Delay permits promotion")
                b.pop()
                continue
            if (b.piece_at(pawn) != chess.Piece(chess.PAWN, us) or
                    b.piece_at(rook) != chess.Piece(chess.ROOK, not us)):
                raise ValueError("Missing pawn or rook")
            for kind in (chess.KNIGHT, chess.BISHOP, chess.ROOK, chess.QUEEN):
                b.push_uci(chess.Move(pawn, rook, kind).uci())
                if (b.piece_at(rook) != chess.Piece(kind, us) or
                        b.piece_at(queen) != chess.Piece(chess.QUEEN, us)):
                    raise ValueError("Missing promoted piece or original queen")
                b.pop()
            covered += 1
            b.pop()
        counts.append(covered)
        if not late:
            b.push(delay)
            if recapture.to_square != delay.to_square:
                raise ValueError("Expected recapture on the checking square")
            b.push_uci(recapture.uci())
            if b.can_claim_draw() or b.is_game_over():
                raise ValueError("Invalid continuation")
    return tuple(counts)


def verify(rows):
    immediate = late = 0
    seen = set()
    for row in rows:
        _, path, d, a, q = row.split("\t")
        direct = after(path)
        if key(direct) in seen:
            raise ValueError("Duplicate start")
        seen.add(key(direct))
        other = split(direct)
        d, a, q = chess.Move.from_uci(d), chess.Move.from_uci(a), chess.parse_square(q)
        x = audit(direct, d, a, chess.G7, chess.H8, q)
        y = audit(other, flip(d), flip(a), chess.G2, chess.H1, chess.square_mirror(q))
        if x != y:
            raise ValueError("Different move counts")
        immediate += x[0]
        late += x[1]
    print(f"Each order allows {immediate} immediate promotions and {late} after recapture")


def write(file, rows):
    file.write_text("".join(row + "\n" for row in rows), encoding="utf-8", newline="\n")


def additions(folder):
    children = {}
    counts = 0
    for row in Path(__file__).with_name("captures.tsv").read_text().splitlines():
        path, d = row.split("\t")
        b = after(path)
        if b.piece_at(chess.Move.from_uci(d).to_square) != chess.Piece(chess.PAWN, chess.WHITE):
            raise ValueError("Expected to take a pawn")
        b.push_uci(d)
        for a in b.legal_moves:
            b.push(a)
            split(b)
            if a.promotion or b.is_checkmate():
                raise ValueError("Allowed promotion or mate")
            group = children.setdefault(key(b), [])
            group.append((b.halfmove_clock, path + " " + d + " " + a.uci()))
            counts += 1
            b.pop()
    # A quiet move and a pawn move can give the same key with different clocks.
    mixed = [group for group in children.values() if len({x[0] for x in group}) > 1]
    print(f"{counts} attacks, {len(children)} keys, {len(mixed)} shared at different clocks")
    write(folder / "added.tsv", (f"{n}\t{p}" for n, p in map(min, children.values())))


def check_list(folder, base):
    old = set(base.read_text(encoding="utf-8-sig").splitlines())
    new = set((folder / "remaining.tsv").read_text().splitlines())
    omitted = set((folder / "omit.tsv").read_text().splitlines())
    added = set((folder / "added.tsv").read_text().splitlines())
    if not omitted <= old - new or not new - old <= added:
        raise ValueError("Wrong requests removed or introduced")
    if (len(old), len(new), len(old - new), len(new - old)) != (936888, 936960, 210, 282):
        raise ValueError("Unexpected book size")
    print("Changed the opening to avoid 210 requests and add 282")


def generate(folder):
    rows = Path(__file__).with_name("delay.tsv").read_text().splitlines()
    live = [s.strip() for s in (folder / "matepaths").read_text().splitlines()]
    if len(rows) != 11 or len(live) != 22:
        raise ValueError("Expected eleven pairs")
    verify(rows)
    write(folder / "omit.tsv", ("\t".join(row.split("\t")[:2]) for row in rows))
    additions(folder)
    for i, row in enumerate(rows):
        (folder / f"Delay{i}.lean").write_text(
            export(i, row, live[2*i], live[2*i+1]), encoding="utf-8", newline="\n")


if __name__ == "__main__":
    if len(sys.argv) == 2:
        generate(Path(sys.argv[1]))
    else:
        check_list(Path(sys.argv[1]), Path(sys.argv[2]))

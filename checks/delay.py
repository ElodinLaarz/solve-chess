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

private theorem blackFirst : fast [delay] .black ⟨g7,h8,{q}⟩ direct now = true := by
  checkPromotion

private theorem blackLast : fast [] .black ⟨g7,h8,{q}⟩ (direct ++ [delay,recapture]) later = true := by
  checkPromotion

private theorem whiteFirst : fast [move delay] .white ⟨g2,h1,sq {q}⟩ other
    (now.map (List.map move)) = true := by
  checkPromotion

private theorem whiteLast : fast [] .white ⟨g2,h1,sq {q}⟩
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
    if delay not in b.legal_moves or not b.gives_check(delay):
        raise ValueError("Expected a check")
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


def third_start(rows, folder):
    # Each line starts after the first check and the chosen recapture.
    # In the other order the same moves occur two plies later.
    paths = []
    for row in rows:
        _, ms, d, a, _ = row.split("\t")
        root, first, answer = ms.rsplit(" ", 2)
        paths.append((root, first, answer, d, a))
    root, d, a, e, b = paths[0]
    if paths[1] != (root, e, b, d, a):
        raise ValueError("Mismatched check orders")
    start = after(root)
    for board in (start, split(start)):
        checks = []
        for m in board.legal_moves:
            board.push(m)
            if not any(x.promotion for x in board.legal_moves):
                checks.append(m if board.turn == chess.WHITE else flip(m))
            board.pop()
        if sorted(m.uci() for m in checks) != sorted([d, e]):
            raise ValueError("Unexpected delays")
    write(folder / "start.tsv", [f"{start.halfmove_clock}\t{root}"])
    before = root.rsplit(" ", 2)[0] + " g8f6"
    parent = after(before)
    rows = []
    for m in parent.legal_moves:
        parent.push(m)
        split(parent)
        rows.append(f"{parent.halfmove_clock}\t{before} {m.uci()}")
        parent.pop()
    if len(rows) != 23:
        raise ValueError("Unexpected number of continuations")
    write(folder / "capture.tsv", rows)


def join(folder, base, expanded=False):
    """The knight and g-pawn can move in either order. Keep clock zero."""
    old = base.read_text(encoding="utf-8-sig").splitlines()
    if expanded:
        omit = (folder / "start.tsv").read_text().splitlines()
        if len(omit) != 1 or old.count(omit[0]) != 1:
            raise ValueError("Missing promotion target")
        old.remove(omit[0])
    slow = "1\tf2f4 e7e5 g2g3 f8b4 f4f5 b4e7 f5f6 g8f6 g1f3"
    if old.count(slow) != 1:
        raise ValueError("Missing clock-one request")
    i = old.index(slow)
    earlier = after(slow.split("\t")[1])
    new = {}
    for row in (folder / "capture.tsv").read_text().splitlines():
        b = after(row.split("\t")[1])
        if key(b) == key(earlier):
            if (b.halfmove_clock != 0 or earlier.halfmove_clock != 1 or
                    key(split(b)) != key(split(earlier))):
                raise ValueError("Invalid shared request")
            old[i] = row
        else:
            # Use a stable order for the distinct piece placements.
            placement = (b.occupied_co[chess.WHITE], b.pawns, b.knights, b.bishops,
                         b.rooks, b.queens, b.kings)
            new[placement] = row
    if len(old) != (939951 if expanded else 936960) or len(new) != 22 or old[i] == slow:
        raise ValueError("Expected one request shared with the prior list")
    output = "expanded.tsv" if expanded else "all.tsv"
    write(folder / output, old + [new[k] for k in sorted(new)])


def generate(folder, third=False):
    source = "third.tsv" if third else "delay.tsv"
    rows = Path(__file__).with_name(source).read_text().splitlines()
    live = [s.strip() for s in (folder / "matepaths").read_text().splitlines()]
    if len(rows) != (2 if third else 11) or len(live) != 2 * len(rows):
        raise ValueError("Unexpected example count")
    verify(rows)
    if third:
        third_start(rows, folder)
    else:
        write(folder / "omit.tsv", ("\t".join(row.split("\t")[:2]) for row in rows))
        additions(folder)
    for i, row in enumerate(rows):
        j = i + 11 if third else i
        (folder / f"Delay{j}.lean").write_text(
            export(j, row, live[2*i], live[2*i+1]), encoding="utf-8", newline="\n")


if __name__ == "__main__":
    if len(sys.argv) == 2:
        generate(Path(sys.argv[1]))
    elif sys.argv[2] == "--third":
        generate(Path(sys.argv[1]), third=True)
        if len(sys.argv) == 5:
            join(Path(sys.argv[1]), Path(sys.argv[3]))
            join(Path(sys.argv[1]), Path(sys.argv[4]), expanded=True)
    else:
        check_list(Path(sys.argv[1]), Path(sys.argv[2]))

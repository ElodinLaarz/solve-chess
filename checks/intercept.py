"""Generate and independently check the two knight captures and their exits."""
from pathlib import Path
import sys

import chess

from direct import key
from lines import split
from overlap import after

here = Path(__file__).parent
early = "b1c3 e7e5 h2h4 f8b4 h4h5 d8g5 h5h6"
late = "b1c3 e7e5 c3d5 b8c6 h2h4 f8b4 h4h5 g8f6 h5h6 f6g8 d5c3"
threat = early + " g5d8 h6g7"


def entry(b):
    return str(b.halfmove_clock) + "\t" + " ".join(m.uci() for m in b.move_stack)


def write(path, rows):
    path.write_text("".join(row + "\n" for row in rows), encoding="utf-8")


def mates(b):
    for m in b.legal_moves:
        b.push(m)
        won = b.is_checkmate()
        b.pop()
        if won:
            yield m


def forces_promotion(b):
    if not any(b.legal_moves):
        raise ValueError("Expected a legal reply")
    for m in b.legal_moves:
        b.push(m)
        can = any(a.promotion for a in b.legal_moves)
        b.pop()
        if not can:
            return False
    return True


def build(folder):
    bad = after(threat)
    transposed = after(late + " c6b8 h6g7")
    if key(bad) != key(transposed) or bad.halfmove_clock != transposed.halfmove_clock:
        raise ValueError("Different promotion threats")
    if not all(forces_promotion(b) for b in [bad, transposed, split(bad), split(transposed)]):
        raise ValueError("Expected an unavoidable promotion")
    write(folder / "omit.tsv", [entry(bad)])
    rows, won = [], []
    for prefix in [early, late]:
        b = after(prefix + " g8h6")
        if b.halfmove_clock or len(list(b.legal_moves)) != 24:
            raise ValueError("Expected 24 replies at clock zero")
        for m in b.legal_moves:
            if m.promotion:
                raise ValueError("Promotion after the capture")
            b.push(m)
            pair = split(b)
            rows.append(entry(b))
            left = [a.uci() for a in mates(b)]
            right = [a.uci() for a in mates(pair)]
            if prefix == early and m.uci() in ("f2f3", "f2f4"):
                if left != ["g5g3"] or right != ["g4g6"]:
                    raise ValueError("Wrong mating move")
                won.append(entry(b))
            elif left or right:
                raise ValueError("Unexpected mate in one")
            b.pop()
    if len(won) != 2:
        raise ValueError("Missing f-pawn reply")
    write(folder / "mate.tsv", won)
    write(folder / "knight.tsv", rows)
    targets = (here / "intercept_targets.tsv").read_text(encoding="utf-8").splitlines()
    if len(targets) != 280:
        raise ValueError("Expected 280 shared targets")
    write(folder / "extra.tsv", rows + targets)
    print("Checked 48 pairs including two mates in one")


def forced(rows):
    for row in rows:
        # A white pawn can only reach the seventh rank from the sixth.
        # The full Lean test also checks all other requests.
        path = row.split("\t")[1]
        if not any(m[1] == "6" and m[3] == "7" for m in path.split()[::2]):
            continue
        b = after(path)
        if not b.pawns & b.occupied_co[chess.WHITE] & chess.BB_RANK_7:
            continue
        direct = forces_promotion(b)
        if direct != forces_promotion(split(b)):
            raise ValueError("Different promotion results")
        if direct:
            yield row


def compare(folder, base):
    def read(file):
        return set(file.read_text(encoding="utf-8-sig").splitlines())

    old = read(base)
    targets = read(here / "intercept_targets.tsv")
    fixed = read(folder / "fixed.tsv")
    knight = read(folder / "knight.tsv")
    final = read(folder / "final.tsv")
    if fixed - old != targets or len(old - fixed) != 579:
        raise ValueError("Wrong shared targets or missing reduction")
    if final - fixed != knight - read(folder / "mate.tsv") or len(fixed - final) != 7:
        raise ValueError("Unexpected changes outside the two branches")
    # Check the union once. The fixed book still includes the threat.
    lost = set(forced(old | fixed | final))
    if lost != read(folder / "omit.tsv") or not lost <= old & fixed or lost & final:
        raise ValueError("Unexpected forced promotion")
    print("579 replaced by 280, then 7 avoided and 46 added")
    print("One forced promotion before the captures and none after")


if __name__ == "__main__":
    out = Path(sys.argv[1])
    if len(sys.argv) == 2:
        build(out)
    else:
        compare(out, Path(sys.argv[2]))

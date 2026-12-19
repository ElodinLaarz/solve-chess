# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Measure the direct opening cuts and export a minimum-clock path per key."""

import argparse
import csv
from pathlib import Path
import sys

import chess

from sixth import read_rows


def key(board):
    """The same fields as the repetition key, on a legally reached board."""
    ep = board.ep_square if board.has_legal_en_passant() else None
    return (board.occupied_co[chess.WHITE], board.occupied_co[chess.BLACK],
            board.pawns, board.knights, board.bishops, board.rooks, board.queens,
            board.kings, board.turn, board.castling_rights, ep)


def offered(board, history):
    # A capture reduces the total piece count and cannot restore an
    # earlier key. Every other reply leaves the attacker's occupied
    # squares unchanged. This rejects most boards before move generation.
    attacker = not board.turn
    index = 0 if attacker == chess.WHITE else 1
    if not any(k[index] == board.occupied_co[attacker] and k[8] == attacker for k in history):
        return False
    for reply in board.generate_legal_moves():
        board.push(reply)
        hit = key(board) in history
        board.pop()
        if hit:
            return True
    return False


def explore(path, side, output):
    tables = read_rows(path, side)
    board = chess.Board()
    prefix = ("g8f6", "f6g8") if side == "White" else ("g1f3", "f3g1")
    trail = [key(board)]
    if side == "Black":
        board.push_uci("a2a3")
        trail.append(key(board))
    counts = [0, 0, 0]
    minima = [{}, {}, {}]
    paths = {}

    def walk(depth, repeated, declined):
        for move in list(board.legal_moves):
            board.push(move)
            at = key(board)
            repeats = repeated or at in trail
            blocked = declined or (not repeats and offered(board, trail))
            trail.append(at)
            if depth < 2:
                board.push_uci(prefix[depth])
            else:
                stage = "third" if depth == 2 else "fourth"
                _, reply = tables[stage][board.epd()]
                if reply not in board.legal_moves:
                    raise ValueError(f"Illegal reply after {board.move_stack}")
                board.push(reply)
            end = key(board)
            repeats = repeats or end in trail
            if depth < 3:
                trail.append(end)
                walk(depth + 1, repeats, blocked)
                trail.pop()
            else:
                for i, skip in enumerate((False, repeats, repeats or blocked)):
                    if skip:
                        continue
                    counts[i] += 1
                    clock = board.halfmove_clock
                    if end not in minima[i] or clock < minima[i][end]:
                        minima[i][end] = clock
                        if i == 2:
                            paths[end] = tuple(m.uci() for m in board.move_stack)
            board.pop()
            trail.pop()
            board.pop()

    walk(0, False, False)
    later = sum(clock > minima[0][k] for k, clock in minima[2].items())
    observed = (tuple(counts), tuple(map(len, minima)), later)
    expected = {
        "White": ((301708, 296828, 292795), (30395, 30395, 30394), 32),
        "Black": ((301532, 296712, 292759), (30654, 30654, 30653), 31),
    }
    if observed != expected[side]:
        raise ValueError(f"Unexpected cut against {side}, {observed}")
    print(f"Against {side}, {counts[2]:,} direct paths give {len(paths):,} keys. "
          f"The minimum clock increases at {later} keys.", file=sys.stderr)
    if output is not None:
        for end, moves in paths.items():
            output.writerow([side, minima[2][end], " ".join(moves)])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rows", type=Path, help="TSV from tools/FifthExport.lean")
    parser.add_argument("--keys", action="store_true", help="write a TSV of retained keys to stdout")
    parser.add_argument("--side", choices=("White", "Black"), help="attacking color")
    args = parser.parse_args()
    out = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n") if args.keys else None
    for side in ([args.side] if args.side else ["White", "Black"]):
        explore(args.rows, side, out)


if __name__ == "__main__":
    main()

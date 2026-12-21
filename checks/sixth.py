# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Replay the actual player, then look one attack beyond the kernel proof."""

import argparse
from concurrent.futures import ProcessPoolExecutor
import csv
from pathlib import Path

import chess


def read_rows(path, side):
    tables = {"third": {}, "fourth": {}}
    with path.open(encoding="utf-8-sig", newline="") as file:
        for stage, attacker, clock, line, action in csv.reader(file, delimiter="\t"):
            if attacker not in ("White", "Black") or stage not in tables:
                raise ValueError(f"Unknown row for {attacker} on {stage}")
            if attacker != side:
                continue
            board = chess.Board()
            for move in line.split():
                board.push_uci(move)
            reply = chess.Move.from_uci(action)
            if board.halfmove_clock != int(clock) or reply not in board.legal_moves:
                raise ValueError(f"Bad clock or reply after {line}")
            key = board.epd()
            if key in tables[stage]:
                raise ValueError(f"Duplicate {stage} key after {line}")
            tables[stage][key] = (int(clock), reply)
    return tables


def cover(side, tables):
    """Recreate every path. Check even the clocks lost when the export merged paths."""
    board = chess.Board()
    minima = {"third": {}, "fourth": {}}
    prefix = ("g8f6", "f6g8") if side == "White" else ("g1f3", "f3g1")

    def walk(depth):
        total = 0
        for move in list(board.legal_moves):
            board.push(move)
            if depth < 2:
                board.push_uci(prefix[depth])
            else:
                stage = "third" if depth == 2 else "fourth"
                key = board.epd()
                clock = board.halfmove_clock
                seen = minima[stage]
                seen[key] = min(clock, seen.get(key, clock))
                if key not in tables[stage]:
                    raise ValueError(f"Missing {stage} reply after {board.move_stack}")
                reply = tables[stage][key][1]
                if reply not in board.legal_moves:
                    raise ValueError(f"Illegal {stage} reply after {board.move_stack}")
                board.push(reply)
            total += walk(depth + 1) if depth < 3 else 1
            board.pop()
            board.pop()
        return total

    if side == "Black":
        board.push_uci("a2a3")
    total = walk(0)
    for stage, table in tables.items():
        if not table or minima[stage] != {k: row[0] for k, row in table.items()}:
            raise ValueError(f"Wrong keys or clocks at {side}'s {stage} attack")
    return total


def allows_mate(board):
    for move in board.generate_legal_moves():
        board.push(move)
        mate = board.is_checkmate()
        board.pop()
        if mate:
            return True
    return False


def escape(board):
    """Try the first legal reply that gives no mate in one."""
    for reply in board.generate_legal_moves():
        board.push(reply)
        safe = not allows_mate(board)
        board.pop()
        if safe:
            return reply
    return None


def check_sixth(rows):
    attacks = 0
    for key, (_, chosen) in rows:
        board, _ = chess.Board.from_epd(key)
        board.push(chosen)
        for attack in list(board.legal_moves):
            board.push(attack)
            attacks += 1
            if escape(board) is None and not board.is_stalemate():
                raise ValueError(f"No defense from {key} after {chosen} {attack}")
            board.pop()
    return attacks


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rows", type=Path, help="TSV from tools/FifthExport.lean")
    parser.add_argument("--side", choices=("White", "Black"), help="attacking color")
    parser.add_argument("--jobs", type=int, default=1, help="workers for the sixth attack")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    for side in ([args.side] if args.side else ["White", "Black"]):
        tables = read_rows(args.rows, side)
        paths = cover(side, tables)
        print(f"Against {side}, {paths:,} paths, {len(tables['third']):,} third keys, "
              f"{len(tables['fourth']):,} fourth keys", flush=True)
        rows = list(tables["fourth"].items())
        if args.jobs == 1:
            attacks = check_sixth(rows)
        else:
            chunks = (rows[i:i+256] for i in range(0, len(rows), 256))
            with ProcessPoolExecutor(max_workers=args.jobs) as pool:
                attacks = sum(pool.map(check_sixth, chunks))
        print(f"Survived {attacks:,} fifth attacks and every sixth attack by {side}", flush=True)


if __name__ == "__main__":
    main()

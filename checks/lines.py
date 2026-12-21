# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Play both winning strategies against every escape in the solved pairs."""

import csv
from pathlib import Path
import subprocess
import sys

import chess

from direct import key
from rush import exits


def flip(move):
    return chess.Move(chess.square_mirror(move.from_square), chess.square_mirror(move.to_square),
                      move.promotion)


def split(direct):
    first, jump, *tail = direct.move_stack
    if jump.uci() != "e7e5":
        raise ValueError("Expected an e-file opening")
    line = [chess.Move.from_uci("e2e3"), flip(first), chess.Move.from_uci("e3e4"),
            *map(flip, tail)]
    board = chess.Board()
    for move in line:
        board.push_uci(move.uci())
    if key(board) != key(direct.mirror()) or board.halfmove_clock != direct.halfmove_clock:
        raise ValueError("Histories do not match")
    return board


def play(player, board, start, budget, choose=False):
    """Use the proved player for its choices and python-chess for all attacks."""
    if board.is_checkmate() and not choose:
        yield tuple(board.move_stack)
        return
    if not budget or board.is_game_over(claim_draw=True):
        raise ValueError(f"No forced mate at {board.fen()}")
    if choose:
        line = [m.uci() for m in board.move_stack]
        print(*line[:start], "--", *line[start:], "?", file=player.stdin, flush=True)
        result = player.stdout.readline().split()
        if result[:-1] != line:
            raise ValueError(f"Invalid continuation after {line}")
        board.push_uci(result[-1])
        yield from play(player, board, start, budget - 1)
        board.pop()
    else:
        for escape in board.generate_legal_moves():
            board.push(escape)
            yield from play(player, board, start, budget, choose=True)
            board.pop()


def cases(command, source):
    data = subprocess.check_output([*command, "--library"], text=True)
    depths = {}
    for row in data.splitlines():
        budget, history = row.split("\t")
        b = chess.Board()
        for m in history.split():
            b.push_uci(m)
        line = tuple(b.move_stack)
        depths[line] = min(int(budget), depths.get(line, int(budget)))
        if source == "--library":
            yield b, int(budget)
    if source != "--library":
        with Path(source).open(encoding="utf-8-sig") as f:
            for b in exits(f):
                yield b, depths[tuple(b.move_stack)]


def main():
    exe, source, *options = sys.argv[1:]
    if source == "--library" and len(options) == 2 and options[0] == "--responses":
        command = [exe, options[1]]
    elif options in ([], ["--joint"]):
        command = [exe, *options]
    else:
        raise ValueError("Usage: lines.py EXE EXITS.tsv|--library [--joint|--responses FILE]")
    output = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    count = lines = 0
    with subprocess.Popen([*command, "--batch"], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, text=True) as player:
        for count, (board, budget) in enumerate(cases(command, source), start=1):
            for color, start in [("Black", board), ("White", split(board))]:
                n = len(start.move_stack)
                for path in play(player, start, n, budget, choose=options[:1] == ["--responses"]):
                    output.writerow([count, color, n, " ".join(m.uci() for m in path)])
                    lines += 1
        player.stdin.close()
        if player.wait() or player.stdout.read():
            raise ValueError("Unexpected player output or exit status")
    if not lines:
        raise ValueError("No solved pairs")
    print(f"Played both colors in {count} pairs, {lines} lines to mate", file=sys.stderr)


if __name__ == "__main__":
    main()

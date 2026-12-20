# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Play the compiled circuit defense in both colors up to mate or first return."""

from collections import Counter
from pathlib import Path
import subprocess
import sys

import chess

from direct import key
from lines import cases, split


def ask(player, b, start):
    line = [m.uci() for m in b.move_stack]
    print(*line[:start], "--", *line[start:], "?", file=player.stdin, flush=True)
    reply = player.stdout.readline().split()
    if not reply or reply[:-1] != line or b.is_game_over():
        raise ValueError(f"Bad reply after {line}")
    b.push_uci(reply[-1])
    if not b.is_check():
        raise ValueError(f"Missing check at {b.fen()}")


def challenge(player, b, start, past):
    """A different safe check can be selected at a transposition."""
    here = key(b)
    if here in past or b.is_checkmate():
        tag = "back" if here in past else "mate"
        yield tag, " ".join(m.uci() for m in b.move_stack)
        return
    if b.is_game_over(claim_draw=True) or not b.is_check():
        raise ValueError(f"Unexpected ending at {b.fen()}")
    for m in list(b.legal_moves):
        b.push(m)
        ask(player, b, start)
        yield from challenge(player, b, start, past | {here})
        b.pop()
        b.pop()


def repeat_to_draw(player, line, start):
    """Keep taking the same escapes and test the response up to fivefold."""
    board = chess.Board()
    moves = line.split()
    path = {}
    for i, token in enumerate(moves):
        if i >= start and (i - start) % 2 == 0:
            path[key(board)] = i
        board.push_uci(token)
    loop = moves[path[key(board)]:]
    for _ in range(3):
        for m, reply in zip(loop[::2], loop[1::2]):
            board.push_uci(m)
            if board.is_game_over():
                break
            ask(player, board, start)
            if board.peek().uci() != reply:
                raise ValueError("The reply changed on this loop")
            if board.is_game_over():
                break
        if board.is_game_over():
            break
    if not board.is_fivefold_repetition():
        raise ValueError("Expected automatic draw by repetition")


def partial_coverage(rows, starts):
    """Count attacks with a certified first check, keeping transpositions."""
    used = set()
    exits = hits = total = 0
    for row in rows:
        board = chess.Board()
        for word in row.split("\t")[-1].split():
            board.push_uci(word)
        matched = 0
        options = list(board.legal_moves)
        for m in options:
            board.push(m)
            here = key(board)
            if here in starts:
                matched += 1
                used.add(here)
            board.pop()
        if matched:
            exits += 1
            hits += matched
            total += len(options)
    return exits, hits, total, len(used)


def audit(folder, lines, starts):
    common = None
    for name, expected, coverage in [("queen", 19794, (36, 53, 737, 47)),
                                     ("queen-material", 20161, (35, 52, 713, 46))]:
        def rows(suffix):
            return (folder / f"{name}-{suffix}.tsv").read_text(encoding="utf-8-sig").splitlines()

        old = [row for row in rows("joint-book") if row.split("\t")[1] == "exit"]
        closed = rows("circuits")
        if len(old) != expected or len(closed) != 2 or len(set(closed)) != 2:
            raise ValueError("Unexpected exit counts")
        if [row for row in old if row not in closed] != rows("remaining"):
            raise ValueError("Changed a remaining obligation")
        if [row for row in old if row in closed] != closed:
            raise ValueError("Changed a discharged obligation")
        if any(lines.get(line) != int(tick) for _, _, tick, line in
               (row.split("\t") for row in closed)):
            raise ValueError("Not a checked opening at the stated clock")
        if common is not None and common != set(closed):
            raise ValueError("Different pairs closed")
        common = set(closed)
        measured = partial_coverage(rows("remaining"), starts)
        if measured != coverage:
            raise ValueError(f"Unexpected coverage of fifth attacks {measured}")
        print(f"{name} kept {expected - len(closed)} open pairs", file=sys.stderr)


def main(exe, folder):
    command = [exe, "--circuits"]
    seen, starts, lines, totals = set(), set(), {}, Counter()
    repeated = set()
    with subprocess.Popen([*command, "--batch"], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE, text=True) as player:
        for i, (b, _) in enumerate(cases(command, "--library")):
            lines[" ".join(m.uci() for m in b.move_stack)] = b.halfmove_clock
            for color, board in [("Black", b), ("White", split(b))]:
                start = len(board.move_stack)
                before = board.copy()
                before.pop()
                if color == "Black":
                    starts.add(key(before))
                history = tuple(before.move_stack)
                if history not in seen:
                    seen.add(history)
                    ask(player, before, start - 1)
                    if before.move_stack != board.move_stack:
                        raise ValueError("Wrong first check")
                for tag, line in challenge(player, board, start, set()):
                    print(i, color, start, tag, line, sep="\t")
                    totals[tag] += 1
                    if tag == "back" and (i, color) not in repeated:
                        repeat_to_draw(player, line, start)
                        repeated.add((i, color))
        player.stdin.close()
        if player.wait() or player.stdout.read():
            raise ValueError("Unexpected exit or player output")
    if len(lines) != 54 or len(seen) != 104 or len(repeated) != 108 or not totals["mate"]:
        raise ValueError("Incomplete circuit library")
    print(f"{len(seen)} entries, {totals['mate']} mates, {totals['back']} returns", file=sys.stderr)
    print(f"Played to fivefold in {len(repeated)} histories", file=sys.stderr)
    audit(Path(folder), lines, starts)


if __name__ == "__main__":
    main(*sys.argv[1:])

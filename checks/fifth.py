# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Independently check both defenses against every legal attack through turn five."""

from collections import Counter
import sys
import chess


# Normalize the attacker to White. The extra move in the other
# orientation becomes a black pawn advance before White starts.
START = chess.Board()
FIXED = {chess.parse_square(s) for s in "c7 d7 e7 f7 g7 c8 d8 e8 f8 g8 h8".split()}
KNIGHT = chess.Piece(chess.KNIGHT, chess.WHITE)
KING = chess.Piece(chess.KING, chess.WHITE)
SPECIAL = "b8c6 h6f7 f7e8 g8f6 f7f6 f7e6".split()
SOURCES = dict(c7="d8", d7="c8", e7="d8", f7="e8", g7="f8",
               d6="c7", f6="g7", c8="a8", f8="e8", g8="h8", d8="e8")


def ready(board):
    return (all(board.piece_at(s) == START.piece_at(s) for s in FIXED)
            and all(board.piece_at(s) != KNIGHT for s in (chess.D6, chess.F6))
            and board.piece_at(chess.H6) != KING and not board.occupied_co[chess.BLACK] & chess.BB_H6)


def clear(board):
    return (not any(board.is_attacked_by(chess.WHITE, t) for t in FIXED)
            and not any(board.attackers_mask(chess.WHITE, t) & board.knights
                        for t in (chess.D6, chess.F6))
            and not board.attackers_mask(chess.WHITE, chess.H6) & board.kings)


def answer(move):
    t = chess.square_name(move.to_square)
    return "g8h6" if t == "h8" else SOURCES[t] + t


def third(board):
    queen = chess.Piece(chess.QUEEN, chess.WHITE)
    if (board.piece_at(chess.C4) == chess.Piece(chess.BISHOP, chess.WHITE)
            and any(board.piece_at(t) == queen for t in (chess.H5, chess.F3))):
        return "g8h6"
    return "b8c6" if ready(board) else answer(board.peek())


def last(board, reply):
    if chess.Move.from_uci(reply) not in board.legal_moves:
        return False
    board.push_uci(reply)
    for move in list(board.legal_moves):
        board.push(move)
        mate = board.is_checkmate()
        board.pop()
        if mate:
            board.pop()
            return False
    board.pop()
    return True


def fourth(board, intact, counts, deep):
    if not intact:
        choices = SPECIAL
        counts["special"] += 1
    elif ready(board):
        counts["preserved"] += 1
        choices = ["g8h6"]
        if not deep:
            board.push_uci(choices[0])
            board.pop()
            return
    else:
        counts["breaches"] += 1
        choices = [answer(board.peek())]
    if not any(last(board, d) for d in choices):
        raise ValueError(f"No reply after {board.move_stack}")


def walk(board, depth, counts, deep):
    for move in list(board.legal_moves):
        board.push(move)
        if depth < 2:
            board.push_uci(("g8f6", "f6g8")[depth])
            walk(board, depth + 1, counts, deep)
        else:
            d = third(board)
            counts[d] += 1
            board.push_uci(d)
            intact = board.ep_square is None and ready(board)
            if intact and clear(board):
                counts["unthreatened"] += 1
            for attack in list(board.legal_moves):
                board.push(attack)
                fourth(board, intact, counts, deep)
                board.pop()
        board.pop()
        board.pop()


def diagonal(board):
    for move in "e2e4 g8f6 f1c4 f6g8 c4f7 e8f7 d1h5".split():
        board.push_uci(move)
    if {m.uci() for m in board.legal_moves} != {"f7e6", "f7f6", "g7g6"}:
        raise ValueError("Unexpected set of replies to the queen check")

    for move in ("f7e6", "f7f6"):
        trial = board.copy()
        trial.push_uci(move)
        trial.push_uci("h5f5")
        if move == "f7e6":
            if [m.uci() for m in trial.legal_moves] != ["e6d6"] or trial.can_claim_draw():
                raise ValueError("The king has an escape")
            trial.push_uci("e6d6")
            trial.push_uci("f5d5")
        if not trial.is_checkmate():
            raise ValueError(f"Failed to mate after {move}")

    board.push_uci("g7g6")
    for attack in list(board.legal_moves):
        board.push(attack)
        if board.piece_at(chess.H7) == chess.Piece(chess.QUEEN, chess.WHITE):
            reply = "h8h7"
        elif board.piece_at(chess.G6) == chess.Piece(chess.QUEEN, chess.WHITE):
            reply = "h7g6"
        else:
            reply = "f7e8"
        if not last(board, reply):
            raise ValueError(f"Failed to survive the sixth attack after {attack}")
        board.pop()


def check(white, deep):
    board = chess.Board()
    if not white:
        board.push_uci("a2a3")
        board = board.mirror()
    diagonal(board.copy())
    counts = Counter()
    walk(board, 0, counts, deep)
    expected = {
        "b8c6": 11001 if white else 10999, "g8h6": 8,
        "e8f7": 10, "c8d7": 8, "f8g7": 6, "d8c7": 5,
        "d8e7": 4, "c7d6": 4, "g7f6": 2,
        "unthreatened": 9251 if white else 9249,
        "preserved": 298166 if white else 297990,
        "breaches": 2319, "special": 1223,
    }
    if counts != expected:
        raise ValueError(counts)
    color = "White" if white else "Black"
    print(f"Against {color}, {counts['preserved']} fourth attacks preserve the shelter")
    print(f"  {counts['breaches']} breaches and {counts['special']} other attacks checked", flush=True)


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--deep"]):
        raise SystemExit("Usage: uv run checks/fifth.py [--deep]")
    for white in (True, False):
        check(white, "--deep" in sys.argv)

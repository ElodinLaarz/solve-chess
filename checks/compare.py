"""Generate reproducible state transitions for the optional python-chess comparison."""

from random import Random
import subprocess

import chess


def snapshot(board, move):
    board.push(move)
    # Play stops at five occurrences. The claim flag tests the thresholds
    # independently of terminal status, as CanClaimDrawNow does in Lean.
    count = 1
    while count < 5 and board.is_repetition(count + 1):
        count += 1
    fields = [
        "w" if board.turn else "b",
        board.castling_xfen(),
        chess.square_name(board.ep_square) if board.ep_square is not None else "-",
        board.fen(en_passant="legal").split()[3],
        board.halfmove_clock,
        count,
        count >= 3 or board.halfmove_clock >= 100,
        board.is_check(),
        board.is_checkmate(),
        board.is_stalemate(),
    ]
    state = " ".join(str(v).lower() if isinstance(v, bool) else str(v) for v in fields)
    return f"{move.uci()}|{board.board_fen()}|{state}"


def games():
    # Force a mate, fivefold repetition, en passant and castling before random play.
    for line in [
        "f2f3 e7e5 g2g4 d8h4",
        "g1f3 g8f6 f3g1 f6g8 " * 4,
        "e2e4 a7a6 e4e5 d7d5 e5d6",
        "e2e4 e7e5 g1f3 b8c6 f1b5 a7a6 b5a4 g8f6 e1g1",
    ]:
        board = chess.Board()
        for uci in line.split():
            yield snapshot(board, board.parse_uci(uci))
        yield ""

    rng = Random(2302)
    for _ in range(10):
        board = chess.Board()
        for _ in range(100):
            if board.is_game_over():
                break
            move = rng.choice(sorted(board.legal_moves, key=chess.Move.uci))
            yield snapshot(board, move)
        yield ""


if __name__ == "__main__":
    subprocess.run(
        ["lake", "exe", "planChecks", "--games"],
        input="\n".join(games()),
        text=True,
        check=True,
    )

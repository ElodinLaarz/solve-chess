# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Count all lines of the two attacks checked in Contact.Overload."""

import chess


def guarded(board, attacker):
    # Normalize to White attacking the black king.
    if attacker == chess.BLACK:
        board = board.mirror()
    fixed = {
        "c8": "b", "d8": "q", "e8": "k", "f8": "b", "g8": None, "h8": "r",
        "c7": "p", "d7": "p", "e7": "p", "f7": "p", "g7": "p", "h6": "n",
    }

    def piece(square):
        man = board.piece_at(chess.parse_square(square))
        return man.symbol() if man else None

    return (
        board.ep_square is None
        and all(piece(sq) == man for sq, man in fixed.items())
        and piece("d6") != "N" and piece("f6") != "N"
        and (piece("b8"), piece("a6")) in (("n", None), (None, "n"))
    )


def count_lines(board, attacker, script):
    if not script:
        if not board.is_checkmate() or board.turn == attacker:
            raise ValueError(f"Expected mate at {board.fen()}")
        return 1
    if board.is_game_over() or board.is_repetition(2) or board.halfmove_clock >= 99:
        raise ValueError(f"Early ending or possible draw at {board.fen()}")
    if board.turn == attacker:
        board.push_uci(script[0])
        total = count_lines(board, attacker, script[1:])
        board.pop()
        return total

    total = 0
    for move in list(board.legal_moves):
        free = len(board.piece_map()) < 32 or board.is_capture(move)
        board.push(move)
        if free or guarded(board, attacker):
            total += count_lines(board, attacker, script)
        board.pop()
    if not total:
        raise ValueError(f"No compliant defense at {board.fen()}")
    return total


def main():
    for color, script, expected in [
        (chess.WHITE, "b2b4 b4b5 e2e4 f1c4 g1h3 h3g5 d1h5 h5f7 c4f7", 7),
        (chess.BLACK, "b7b5 b5b4 e7e5 f8c5 g8h6 h6g4 d8h4 h4f2 c5f2", 8),
    ]:
        total = count_lines(chess.Board(), color, script.split())
        if total != expected:
            raise ValueError(f"Expected {expected} lines, found {total}")
        print(f"{chess.COLOR_NAMES[color]} mates on move nine in all {total} lines")


if __name__ == "__main__":
    main()

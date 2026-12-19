# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Replay every opening line up to the first defensive capture."""

from collections import Counter
import chess


def require(ok, board):
    if not ok:
        raise ValueError(f"Unexpected position {board.fen()} after {board.move_stack}")


def delay(white):
    board = chess.Board()
    if not white:
        board.push_uci("c2c3")
    require(not any(board.generate_legal_captures()), board)
    for move in list(board.legal_moves):
        board.push(move)
        board.push_uci("g8f6" if white else "g1f3")
        require(not any(board.generate_legal_captures()), board)
        board.pop()
        board.pop()


def replay(white):
    offers = Counter()
    children = Counter()
    choices = Counter()
    earlier = 0
    board = chess.Board()
    defender = chess.WHITE if white else chess.BLACK
    deadline = 5 if white else 6

    def walk():
        nonlocal earlier
        require(board.ply() < deadline and not board.is_game_over(claim_draw=True), board)
        if board.turn != defender:
            for move in list(board.legal_moves):
                if board.is_capture(move):
                    require(not white and board.ply() == 4, board)
                    earlier += 1
                board.push(move)
                walk()
                board.pop()
            return

        takes = list(board.generate_legal_captures())
        if takes:
            offers[board.epd()] += 1
            for move in takes:
                board.push(move)
                require(board.halfmove_clock == 0 and not board.is_repetition(2), board)
                require(board.occupied_co[not defender].bit_count() == 15, board)
                require(not white or board.occupied_co[chess.WHITE].bit_count() == 16, board)
                children[board.epd()] += 1
                board.pop()
            return

        if board.ply() < 2:
            choice = "e2e3" if white else "e7e6"
        elif white:
            choice = "d1f3"
        elif board.piece_at(chess.B5) == chess.Piece(chess.KNIGHT, chess.WHITE):
            choice = "f8c5"
        else:
            choice = "d8f6"
        choices[choice] += 1
        board.push_uci(choice)
        walk()
        board.pop()

    walk()
    expected = ({"e2e3": 1, "d1f3": 16} if white else
                {"e7e6": 20, "d8f6": 291, "f8c5": 2})
    if choices != expected:
        raise ValueError(choices)
    result = (offers.total(), len(offers), children.total(), len(children), earlier)
    if result != ((368, 256, 815, 589, 0) if white else (7648, 2782, 17028, 6582, 43)):
        raise ValueError(result)
    color = "White" if white else "Black"
    print(f"{color} can capture on {offers.total()} lines at {len(offers)} distinct positions")
    print(f"  {children.total()} legal captures reach {len(children)} distinct positions")


def price(white):
    """Try every pair of opening moves for the side trying to capture."""
    board = chess.Board()
    if not white:
        board.push_uci("c2c3")
    lines = takes = 0
    for first in list(board.legal_moves):
        require(not board.is_capture(first), board)
        board.push(first)
        board.push_uci("g8f6" if white else "g1f3")
        for second in list(board.legal_moves):
            require(not board.is_capture(second), board)
            board.push(second)
            if white:
                reply = "f6g8"
            elif second.uci() in ("c8f5", "d5d4"):
                reply = "d1a4"
            elif second.uci() == "b5b4":
                reply = "c3c4"
            else:
                reply = "f3g1"
            board.push_uci(reply)
            lines += 1
            require(len(board.piece_map()) == 32 and not board.is_game_over(), board)
            for move in list(board.generate_legal_captures()):
                takes += 1
                require(board.piece_type_at(move.from_square) in
                        (chess.KNIGHT, chess.BISHOP, chess.QUEEN), board)
                require(board.piece_type_at(move.to_square) == chess.PAWN, board)
                board.push(move)
                require(any(m.to_square == move.to_square
                            for m in board.generate_legal_captures()), board)
                board.pop()
            board.pop()
            board.pop()
        board.pop()
        board.pop()
    if lines != 445 or takes != (53 if white else 50):
        raise ValueError((lines, takes))
    print(f"  all {takes} captures across {lines} lines permit recapture")


if __name__ == "__main__":
    for white in (True, False):
        delay(white)
        replay(white)
        price(white)

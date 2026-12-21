# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Independently replay the attacks and enumerate tactical alternatives."""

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


def replay(moves):
    board = chess.Board()
    for move in moves.split():
        if board.is_game_over(claim_draw=True):
            raise ValueError(f"Premature ending at {board.fen()}")
        board.push_uci(move)
    if board.is_game_over(claim_draw=True) or board.is_repetition(2):
        raise ValueError(f"Unexpected ending or repetition at {board.fen()}")
    return board


def mates(board):
    result = set()
    for move in list(board.legal_moves):
        board.push(move)
        if board.is_checkmate():
            result.add(move.uci())
        board.pop()
    return result


def replies(board, captures_only=False):
    result = {}
    for move in list(board.legal_moves):
        if captures_only and not board.is_capture(move):
            continue
        board.push(move)
        result[move.uci()] = mates(board)
        board.pop()
    return result


def check_repairs():
    for moves, error, mate, replacement in [
        ("g1h3 e7e5 b1c3 f8c5 c3b5 e8f8 b5c7 g7g5 h3g5 d8f6", "g5f7", "c5f2", "g5h7"),
        ("e2e4 g8h6 d1h5 b8c6 f1c4 c6b4 e1d1 b4c2 h5f7 h6f7 "
         "e4e5 c2a1 b2b3 a1b3 e5e6", "b3c1", "e6f7", "d7e6"),
    ]:
        board = replay(moves)
        answers = replies(board, captures_only=True)
        safe = {d for d, hits in answers.items() if not hits}
        if len(answers) != 3 or mate not in answers[error] or safe != {replacement}:
            raise ValueError(f"Unexpected capture choices at {board.fen()}: {answers}")
        print(f"Only {replacement} of three captures avoids mate in one")


def check_limits():
    board = replay("g1h3 e7e5 b1c3 d8f6 c3b5 e8e7 b5c7 g7g5 h3g5 b8a6 g5f7 a6c5 c7a8 c5e4")
    answers = replies(board)
    for d in ("f2f3", "f2f4"):
        if answers.pop(d):
            raise ValueError(f"Unexpected mate after {d}")
        board.push_uci(d)
        board.push_uci("f6h4")
        if not board.is_check() or not board.legal_moves:
            raise ValueError(f"Expected a non-mating check at {board.fen()}")
        for move in list(board.legal_moves):
            if board.is_capture(move):
                raise ValueError(f"Unexpected capture at {board.fen()}")
            board.push(move)
            if guarded(board, chess.BLACK):
                raise ValueError(f"Unexpected restoration at {board.fen()}")
            board.pop()
        board.pop()
        board.pop()
    if len(answers) != 23 or not all("f6f2" in hits for hits in answers.values()):
        raise ValueError(f"Expected 23 immediate mates at {board.fen()}")
    print("Only f3 and f4 avoid mate in one, both allow a check without capture or restoration")

    board = replay(
        "e2e4 g8h6 d1h5 b8c6 f1c4 c6b4 e1e2 b4c2 c4f7 h6f7 h5h7 c2a1 "
        "h7g6 h8h2 g1f3 h2g2 f3e5 g2f2 e2e3"
    )
    if replies(board, captures_only=True) != {"f2d2": {"g6f7"}}:
        raise ValueError(f"Unexpected capture at {board.fen()}")
    board.push_uci("a1b3")
    board.push_uci("e3f2")
    if board.is_game_over(claim_draw=True) or board.legal_moves.count() != 16:
        raise ValueError(f"Expected 16 legal replies and no claim at {board.fen()}")
    for move in list(board.legal_moves):
        board.push(move)
        board.push_uci("g6f7")
        if not board.is_checkmate():
            raise ValueError(f"Expected mate at {board.fen()}")
        board.pop()
        board.pop()
    print("After Nb3, Kxf2 wins with Qxf7# against all 16 replies")


def capture_replies(board, move):
    if move not in board.legal_moves:
        return None
    board.push(move)
    options = {}
    for reply in list(board.legal_moves):
        board.push(reply)
        captures = list(board.generate_legal_captures())
        board.pop()
        if not captures:
            board.pop()
            return None
        options[reply] = captures
    board.pop()
    return options


def check_entry(attacker, line, setup_length, push, candidates, expected):
    # Repeat the check with and without the central pawn suggestion.
    board = chess.Board()
    choices = None
    moves = line.split()
    for i, uci in enumerate(moves):
        move = board.parse_uci(uci)
        if board.is_game_over(claim_draw=True):
            raise ValueError(f"Early ending at {board.fen()}")
        if board.turn != attacker:
            if i == len(moves) - 2:
                if list(board.legal_moves) != [move] or not board.is_capture(move):
                    raise ValueError(f"Expected a forced recapture at {board.fen()}")
            elif any(board.generate_legal_captures()):
                raise ValueError(f"Earlier capture at {board.fen()}")
            if i < len(moves) - 2 and (setup_length is None or i <= setup_length):
                choices = capture_replies(board, push)
                if (choices is not None) != (i == setup_length):
                    raise ValueError(f"Unexpected timing of {push} at {board.fen()}")
        board.push(move)
    if not board.is_checkmate() or board.turn == attacker:
        raise ValueError(f"Expected mate at {board.fen()}")
    if setup_length is None:
        print(f"The slower attack prevents {push} from forcing a capture before mate")
        return
    if choices is None or len(choices) != expected:
        raise ValueError(f"Expected {expected} replies after {push}")
    board = replay(" ".join(moves[:setup_length]))
    board.push(push)
    for reply, captures in choices.items():
        board.push(reply)
        if board.is_game_over(claim_draw=True):
            raise ValueError(f"Unexpected ending after {reply}")
        for capture in candidates:
            if capture not in captures:
                continue
            board.push(capture)
            safe = not mates(board)
            if len(board.pieces(chess.KING, attacker)) != 1 or (
                chess.popcount(board.occupied_co[attacker]) != 15
                or chess.popcount(board.occupied_co[not attacker]) not in (15, 16)
                or board.halfmove_clock != 0 or board.is_repetition(2)
            ):
                raise ValueError(f"Invalid material or history at {board.fen()}")
            board.pop()
            if safe:
                break
        else:
            raise ValueError(f"No listed capture avoids immediate mate after {reply}")
        board.pop()
    print(f"{push} gives a capture avoiding immediate mate against all {expected} replies")


def check_all_suggestions(attacker, line, expected):
    board = chess.Board()
    total = 0
    moves = line.split()
    for i, uci in enumerate(moves):
        if board.is_game_over(claim_draw=True) or board.is_repetition(2):
            raise ValueError(f"Premature ending or repetition at {board.fen()}")
        move = board.parse_uci(uci)
        if board.turn != attacker:
            if i == len(moves) - 2:
                if list(board.legal_moves) != [move] or not board.is_capture(move):
                    raise ValueError(f"Expected one legal recapture at {board.fen()}")
            else:
                if any(board.generate_legal_captures()):
                    raise ValueError(f"Premature capture at {board.fen()}")
                for suggestion in list(board.legal_moves):
                    if capture_replies(board, suggestion) is not None:
                        raise ValueError(f"{suggestion} guarantees a capture at {board.fen()}")
                    total += 1
        board.push(move)
    if not board.is_checkmate() or board.turn == attacker:
        raise ValueError(f"Expected mate at {board.fen()}")
    if total != expected:
        raise ValueError(f"Expected {expected} legal suggestions, found {total}")
    print(f"{chess.COLOR_NAMES[attacker]} mates after ruling out {total} suggestions")


def main():
    for color, script, expected in [
        (chess.WHITE, "b2b4 b4b5 e2e4 f1c4 g1h3 h3g5 d1h5 h5f7 c4f7", 7),
        (chess.BLACK, "b7b5 b5b4 e7e5 f8c5 g8h6 h6g4 d8h4 h4f2 c5f2", 8),
    ]:
        total = count_lines(chess.Board(), color, script.split())
        if total != expected:
            raise ValueError(f"Expected {expected} lines, found {total}")
        print(f"{chess.COLOR_NAMES[color]} mates on move nine in all {total} lines")
    check_repairs()
    check_limits()
    check_all_suggestions(
        chess.WHITE, "c2c3 g8h6 e2e3 b8c6 g1h3 a8b8 h3g5 b8a8 f1c4 a8b8 d1h5 b8a8 h5f7 h6f7 c4f7", 121,
    )
    check_all_suggestions(
        chess.BLACK, "g1h3 e7e6 b1c3 c7c6 a1b1 g8h6 b1a1 h6g4 a1b1 f8c5 b1a1 d8h4 a1b1 h4f2 h3f2 c5f2", 143,
    )
    check_entry(
        chess.WHITE, "e2e4 g8h6 f1c4 b8c6 g1h3 a8b8 h3g5 b8a8 d1h5 a8b8 h5f7 h6f7 c4f7", 5,
        chess.Move.from_uci("d7d5"),
        list(map(chess.Move.from_uci, "d5e4 c8h3".split())), 34,
    )
    check_entry(
        chess.BLACK, "g1h3 e7e5 b1c3 f8c5 a1b1 g8h6 b1a1 h6g4 a1b1 d8h4 b1a1 h4f2 h3f2 c5f2", 4,
        chess.Move.from_uci("d2d4"),
        list(map(chess.Move.from_uci, "d4e5 d1d4 c3e4".split())), 33,
    )
    check_entry(
        chess.WHITE, "e2e3 g8h6 f1c4 b8c6 g1f3 a8b8 f3g5 b8a8 d1h5 a8b8 h5f7 h6f7 c4f7",
        None, chess.Move.from_uci("d7d5"), [], 0,
    )
    check_entry(
        chess.BLACK, "g1h3 e7e6 b1c3 f8c5 a1b1 g8f6 b1a1 f6g4 a1b1 d8h4 b1a1 h4f2 h3f2 c5f2",
        None, chess.Move.from_uci("d2d4"), [], 0,
    )


if __name__ == "__main__":
    main()

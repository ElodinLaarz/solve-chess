# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Regression tests for the PR boards. Run with uv run tools/test_board.py."""

import unittest
from xml.etree import ElementTree as ET

import chess

from board import ROOT, SVG, markdown, path_for, render


PERPETUAL = (
    "e2e3 b8c6 g1f3 c6e5 f1e2 e5g4 f3e5 c7c5 e5c6 b7b6 c6b4 c8b7 "
    "b1c3 b7c6 c3b5 e7e5 e1g1 d8e7 g1h1 e8c8 f1g1 c8b8 e2f1 b8a8 "
    "c2c3 g8f6 d1c2 f6h5 c2b1 h5f4 b5d6 h7h5 b4a6 h5h4 e3e4 h4h3"
).split()


def arrival_examples():
    """Reproduce both opening orders with and without the 98-ply queen tours."""
    rows = (ROOT / "checks/branches.txt").read_text().splitlines()
    starts = [row.split()[4:] for row in rows if row.startswith("start ")]
    tours = (ROOT / "checks/arrivals.txt").read_text().splitlines()
    flip = str.maketrans("12345678", "87654321")
    for row in tours:
        index, *tour = row.split()
        label, move = {"0": ("reset", "h4f2"), "3": ("claim", "h4e1")}[index]
        first, jump, *tail = starts[int(index)]
        for clock, suffix in [(0, []), (98, tour)]:
            name = f"branch-{label}-{clock}"
            yield name, [first, jump, *tail, *suffix], move, clock
            other = ["e2e3", first.translate(flip), "e3e4"]
            other.extend(m.translate(flip) for m in tail + suffix)
            yield name + "-split", other, move.translate(flip), clock


class Boards(unittest.TestCase):
    def test_forced_perpetual(self):
        board = chess.Board()
        for uci in PERPETUAL:
            self.assertFalse(board.is_game_over())
            board.push_uci(uci)
        self.assertEqual(len(board.piece_map()), 32)
        self.assertEqual(board.halfmove_clock, 0)
        self.assertFalse(board.is_repetition(2))
        lap = ["a6c7", "a8b8", "c7a6", "b8a8"]
        for i, uci in enumerate(lap * 4):
            self.assertFalse(board.is_game_over())
            self.assertEqual(board.can_claim_draw(), i >= 7)
            self.assertEqual(board.is_repetition(3), i >= 8)
            if i < 4:
                self.assertEqual(board.legal_moves.count(), [27, 1, 30, 1][i])
                for move in list(board.legal_moves):
                    if move.uci() == uci:
                        continue
                    board.push(move)
                    board.push_uci("g4f2")
                    self.assertTrue(board.is_checkmate(), move)
                    board.pop()
                    board.pop()
            board.push_uci(uci)
            self.assertEqual(board.is_check(), i % 2 == 0)
        self.assertEqual(board.outcome().termination, chess.Termination.FIVEFOLD_REPETITION)
        self.assertEqual(board.halfmove_clock, 16)

    def test_examples_match_their_sources(self):
        queen = "k7/8/2K5/1Q6/8/8/8/8 b - - 98 50"
        shuffle = "k7/2Q5/2K5/8/8/8/8/8 w - - 91 87"
        pawns = "4k3/pppppppp/8/8/8/8/PPPPPPPP/4K3 w - - 0 1"
        line = "Qh2 Ka7 Qc7+ Ka8 Qh2 Ka7".split()
        exchanges = (
            "e2e4 e7e5 a2a3 a7a6 f1a6 f8a3 a6b7 a3b2 c1b2 c8b7 b2e5 b7e4 "
            "e5c7 e4c2 c7b8 c2b1 d1b1 d8b8 b1h7 b8h2 h7g7 h2g2 g7h8 g2h1 "
            "f2f3 f7f6 h8f6 h1f3 g1f3 g8f6 a1a4 a8a5 a4g4 a5g5 f3g5 f6g4 "
            "g5f7 g4f2 e1f2 e8f7 f2e1 f7e8"
        ).split()
        capture = exchanges[:28] + (
            "d2d3 g8e7 f6e7 e8e7 e1d2 a8a1 d2c3 e7d6 c3b2 d6c5 "
            "b2a1 d7d5 g1h3 d5d4 h3f2 f3f2 a1b1 c5b4 b1a1 f2b2"
        ).split()
        wall = (
            "c2c4 c7c5 e2e4 e7e5 b1c3 b8c6 c3d5 c6d4 d5c7 e8e7 c7a8 d4c2 "
            "e1e2 c2a1 f2f3 f7f5 g1h3 g8h6 h3g5 h6g4 g5f7 g4f2 f7h8 f2h1 "
            "h8f7 h1f2 f7d8 e7d8 a8b6 f2d1 b6c8 a1b3 e2d1 b3c1 d1c1 d8c8 "
            "b2b3 h7h5 d2d3 a7a5 g2g4 b7b5 c1d2 g7g5 a2a3 d7d5 d2d1 d5d4 "
            "h2h3 f5f4 d1e1 h5h4 e1f2 b5b4"
        ).split()
        delayed = wall[:44] + "d2c2 d7d5 c2d1".split() + wall[47:] + ["a2a4"]
        queen_exit = "Na3 e5 g4 Bb4 Bg2 Qh4".split()
        threat = "Nf3 e5 Nxe5 Bb4 Ng4 Qh4 Nf6+ Nxf6 g4".split()
        threat_split = "e3 Nf6 e4 Nxe4 Bb5 Ng5 Qh5 Nf3+ Nxf3 g5".split()
        loop = "c3 e5 Qa4 Nc6 d3 Bc5 Bg5 Qxg5 c4".split()
        first = loop + "Qc1+ Qd1 Bb4+ Nc3 Bxc3+ bxc3 Qxc3+ Qd2 Qxa1+".split()
        checked = set()
        for name, fen, moves, arrow in [
            ("sixth-quiet", None, "f2f4 e7e5 e1f2 d8h4 g2g3 f8c5 f2f3 e5e4 f3e4 h4e7 e4d5".split(), "b7b5"),
            ("sixth-quiet-split", None, "e2e3 f7f5 e3e4 e8f7 d1h5 g7g6 f1c4 f7f6 e4e5 f6e5 h5e2 e5d4".split(), "b2b4"),
            ("sixth-run", None, "f2f4 e7e5 e1f2 d8h4 g2g3 f8c5 f2f3 e5e4 f3e4 h4e7".split(), "e4f3"),
            ("sixth-run-split", None, "e2e3 f7f5 e3e4 e8f7 d1h5 g7g6 f1c4 f7f6 e4e5 f6e5 h5e2".split(), "e5f6"),
            ("sixth-take", None, "g1f3 e7e5 f3h4 f8b4 e2e3 d8h4 f1d3 b4d2 e1e2 h4g4".split(), "e2d2"),
            ("sixth-take-split", None, "e2e3 g8f6 e3e4 f6h5 f1b5 e7e6 d1h5 f8d6 b5d7 e8e7 h5g5".split(), "e7d7"),
            ("reuse-check", None, "a2a3 e7e5 e2e4 b8c6 f2f3 c6b8 e1e2 d8h4 a3a4 f8c5 a1a2".split(), "h4f2"),
            ("reuse-check-split", None, "e2e3 a7a6 e3e4 e7e5 b1c3 f7f6 c3b1 e8e7 d1h5 a6a5 f1c4 a8a7".split(), "h5f7"),
            ("reuse-ep", None, "e2e3 e7e5 d1g4 b8c6 e1e2 d8f6 a2a3 f6d8 e2e1 e5e4 f2f4".split(), "e4f3"),
            ("reuse-rights", None, "e2e3 e7e5 d1e2 f8b4 e2g4 b8c6 a2a3 b4f8 f2f3 e5e4 f3f4".split(), None),
            ("reuse-nine", None, "d2d3 e7e5 d1d2 b8c6 e1d1 f8b4 f2f4 d8h4 c2c4 b4d2 d3d4".split(), "h4e1"),
            ("reuse-nine-split", None, "e2e3 d7d6 e3e4 d8d7 b1c3 e8d8 f1b5 f7f5 d1h5 c7c5 b5d7 d6d5".split(), "h5e8"),
            ("cage-single", None, "e2e4 e7e5 f2f3 f8c5 e1e2 d8h4 a2a3 b8c6 a3a4".split(), "h4f2"),
            ("cage-choice", None, "e2e4 e7e5 d1h5 f8c5 f2f4 g8e7 e1e2 e7g6 a2a3 g6h4 a3a4 h4f3 a4a5 d8h4 a5a6 h4f2".split(), "e2d3"),
            ("cage-choice-split", None, "e2e3 e7e5 e3e4 d8h4 f1c4 f7f5 g1e2 e8e7 e2g3 a7a6 g3h5 a6a5 h5f6 a5a4 d1h5 a4a3 h5f7".split(), "e7d6"),
            ("cage-knight", None, "e2e4 e7e5 f2f3 f8c5 e1e2 d8h4 g1h3 h4f2".split(), "h3f2"),
            ("threat-quiet", None, "e2e4 e7e5 e1e2 b8c6 f2f4 f8b4 e2f2 d8h4 f2f3 b4c5 d1e1".split(), "h4e1"),
            ("threat-quiet-split", None, "e2e3 e7e5 e3e4 e8e7 b1c3 f7f5 f1b5 e7f7 d1h5 f7f6 b5c4 d8e8".split(), "h5e8"),
            ("threat-loop", None, "e2e3 e7e5 d1g4 b8c6 e1e2 d8f6 g4g7 f8b4 g7f7 f6f7 d2d4".split(), "f7c4"),
            ("threat-loop-split", None, "e2e3 e7e6 e3e4 d8g5 b1c3 e8e7 d1f3 g5g2 f1b5 g2f2 f3f2 d7d5".split(), "f2c5"),
            ("long-check", None, "e2e3 e7e5 d1g4 b8c6 e1e2 d8f6 g4b4 f8b4 e2d3 f6d8 f1e2".split(), "e5e4"),
            ("long-check-split", None, "e2e3 e7e6 e3e4 d8g5 b1c3 e8e7 d1f3 g5b5 f1b5 e7d6 f3d1 f8e7".split(), "e4e5"),
            ("converge-bishop", None, "d2d4 e7e5 d1d3 f8b4 e1d1 d8h4 d3f3 h4d4 b1d2 b4d2 a1b1 d2b4".split(), "f3d3"),
            ("converge-bishop-split", None, "e2e3 d7d5 e3e4 d8d6 f1b5 e8d8 d1h5 d6f6 h5d5 b8d7 b5d7 a8b8 d7b5".split(), "f6d6"),
            ("converge-queen", None, "d2d4 e7e5 d1d3 f8b4 e1d1 d8h4 b1d2 b4d2 a1b1 d2b4 d3f3 h4d4".split(), "f3d3"),
            ("converge-queen-split", None, "e2e3 d7d5 e3e4 d8d6 f1b5 e8d8 d1h5 b8d7 b5d7 a8b8 d7b5 d6f6 h5d5".split(), "f6d6"),
            ("converge-first", None, "d2d4 e7e5 c1h6 f8b4 b1d2 b4d2 e1d2 g8h6 d2d3 d8g5 d3e4 g5f5".split(), "e4d5"),
            ("converge-first-split", None, "e2e3 d7d5 e3e4 c8h3 f1b5 b8d7 b5d7 e8d7 g1h3 d7d6 d1g4 d6e5 g4f4".split(), "e5d4"),
            ("converge-repeat", None, "d2d4 e7e5 c1h6 f8b4 b1d2 b4d2 e1d2 g8h6 d2d3 d8g5 d3e4 g5f5 e4d5 f5e6 d5e4 e6f5".split(), "e4d5"),
            ("converge-repeat-split", None, "e2e3 d7d5 e3e4 c8h3 f1b5 b8d7 b5d7 e8d7 g1h3 d7d6 d1g4 d6e5 g4f4 e5d4 f4e3 d4e5 e3f4".split(), "e5d4"),
            ("allowance-start", None, "e2e3 e7e5 d1e2 f8b4 f2f4 d8h4 e1d1 e5e4 d2d3 e4d3 b1a3".split(), "d3e2"),
            ("allowance-start-split", None, "e2e3 e7e6 e3e4 d8e7 f1b5 f7f5 d1h5 e8d8 e4e5 d7d6 e5d6 b8a6".split(), "d6e7"),
            ("allowance-push", None, "e2e3 e7e5 d1e2 f8b4 f2f4 d8h4 e1d1 e5e4 d2d3 e4d3 b1a3 d3e2 d1e2 h4e1 e2d3".split(), "d7d5"),
            ("allowance-push-split", None, "e2e3 e7e6 e3e4 d8e7 f1b5 f7f5 d1h5 e8d8 e4e5 d7d6 e5d6 b8a6 d6e7 d8e7 h5e8 e7d6".split(), "d2d4"),
            ("allowance-choice", None, "e2e3 e7e5 d1e2 f8b4 f2f4 d8h4 e1d1 e5e4 d2d3 e4d3 b1a3 d3e2 d1e2 h4e1 e2d3 d7d5 c2c3 c8f5 d3d4".split(), "e1f1"),
            ("allowance-choice-split", None, "e2e3 e7e6 e3e4 d8e7 f1b5 f7f5 d1h5 e8d8 e4e5 d7d6 e5d6 b8a6 d6e7 d8e7 h5e8 e7d6 d2d4 c7c6 c1f4 d6d5".split(), "e8f8"),
            ("rejoin-start", None, "c2c3 e7e5 g2g4 b8c6 c3c4 f8b4 c4c5 c6b8 d1b3 b4c5 b3d1".split(), "c5f2"),
            ("rejoin-target", None, "a2a3 e7e5 c2c3 b8c6 e2e4 d8h4 g2g4 h4d8 a3a4 c6b8 f2f4 d8h4 e1e2".split(), None),
            ("minimum-common", None, "a2a4 e7e5 e2e3 f8b4 d1g4 b8c6 e1d1 e5e4 d1e1 c6b8 h2h3".split(), None),
            ("minimum-common-split", None, "e2e3 a7a5 e3e4 e7e6 f1b5 d8g5 b1c3 e8d8 e4e5 d8e8 c3b1 h7h6".split(), None),
            ("minimum-queen", None, "h2h3 e7e5 h1h2 f8b4 h2h1 d8g5 e2e3 g5d8 d1g4 e5e4 a2a4".split(), None),
            ("minimum-queen-split", None, "e2e3 h7h6 e3e4 h8h7 f1b5 h7h8 d1g4 e7e6 g4d1 d8g5 e4e5 a7a5".split(), None),
            ("minimum-king", None, "a2a4 e7e5 a1a2 f8b4 a2a1 d8g5 e2e3 g5d8 d1g4 e5e4 h2h3".split(), None),
            ("minimum-king-split", None, "e2e3 a7a5 e3e4 a8a7 f1b5 a7a8 d1g4 e7e6 g4d1 d8g5 e4e5 h7h6".split(), None),
            ("minimum-later", None, "b1c3 e7e5 h2h3 f8b4 a2a4 b8c6 e2e3 c6b8 d1g4 e5e4 c3b1".split(), None),
            ("minimum-later-split", None, "e2e3 b8c6 e3e4 h7h6 f1b5 a7a5 b1c3 e7e6 c3b1 d8g5 e4e5 c6b8".split(), None),
            ("net-queen", None, "c2c4 e7e5 d1b3 b8c6 b3d3 f8b4 c4c5 d8h4 d3a6 b4c5 a6b7".split(), "Qxf2+"),
            ("net-queen-split", None, "e2e3 c7c5 e3e4 d8b6 b1c3 b6d6 f1b5 c5c4 d1h5 d6a3 b5c4 a3b2".split(), "Qxf7+"),
            ("net-check", None, "c2c4 e7e5 d1b3 b8c6 b3d3 f8b4 c4c5 d8h4 d3a6 b4c5 a6b7 h4f2 e1d1 f2f1 d1c2".split(), "Nd4+"),
            ("net-check-split", None, "e2e3 c7c5 e3e4 d8b6 b1c3 b6d6 f1b5 c5c4 d1h5 d6a3 b5c4 a3b2 h5f7 e8d8 f7f8 d8c7".split(), "Nd5+"),
            ("net-return", None, "c2c4 e7e5 d1b3 b8c6 b3d3 f8b4 c4c5 d8h4 d3a6 b4c5 a6b7 h4f2 e1d1 f2f1 d1c2 f1f5 c2d1 f5f1 d1c2".split(), "Qf5+"),
            ("net-return-split", None, "e2e3 c7c5 e3e4 d8b6 b1c3 b6d6 f1b5 c5c4 d1h5 d6a3 b5c4 a3b2 h5f7 e8d8 f7f8 d8c7 f8f4 c7d8 f4f8 d8c7".split(), "Qf4+"),
            ("net-four", None, "g1f3 e7e5 e2e3 f8b4 f3e5 d8f6 e5c6 d7c6 d1f3 f6f3 f1a6".split(), "Qxg2"),
            ("net-four-split", None, "e2e3 g8f6 e3e4 e7e6 f1b5 f6e4 d1f3 e4c3 d2c3 d8f6 f3f6 f8a3".split(), "Qxg7"),
            ("intercept-early", None, "b1c3 e7e5 h2h4 f8b4 h4h5 d8g5 h5h6 g8h6".split(), None),
            ("intercept-early-split", None, "e2e3 b8c6 e3e4 h7h5 f1b5 h5h4 d1g4 h4h3 g1h3".split(), None),
            ("intercept-late", None, "b1c3 e7e5 c3d5 b8c6 h2h4 f8b4 h4h5 g8f6 h5h6 f6g8 d5c3 g8h6".split(), None),
            ("intercept-late-split", None, "e2e3 b8c6 e3e4 c6d4 b1c3 h7h5 f1b5 h5h4 g1f3 h4h3 f3g1 d4c6 g1h3".split(), None),
            ("intercept-mate", None, "b1c3 e7e5 h2h4 f8b4 h4h5 d8g5 h5h6 g8h6 f2f3".split(), "Qg3#"),
            ("intercept-mate-split", None, "e2e3 b8c6 e3e4 h7h5 f1b5 h5h4 d1g4 h4h3 g1h3 f7f6".split(), "Qg6#"),
            ("advance-bishop", None, "c2c3 e7e5 e2e4 b8c6 h2h4 c6b8 b2b4 b8c6 a2a4 f8b4 g2g4".split(), "Ba5"),
            ("advance-bishop-split", None, "e2e3 c7c6 e3e4 e7e5 b1c3 h7h5 c3b1 b7b5 b1c3 a7a5 f1b5 g7g5".split(), "Ba4"),
            ("advance-knight", None, "a2a3 e7e5 d2d4 b8c6 h2h4 d8f6 e2e4 f6d8 c2c4 c6d4 f2f4".split(), "d6"),
            ("advance-knight-split", None, "e2e3 a7a6 e3e4 d7d5 b1c3 h7h5 d1f3 e7e5 f3d1 c7c5 c3d5 f7f5".split(), "d3"),
            ("advance-five", None, "c2c3 e7e5 b2b4 b8c6 f2f4 f8b4 h2h4 e5f4 a2a4 f4f3 g2g4 b4c5 f1g2".split(), "Qxh4+"),
            ("advance-five-split", None, "e2e3 c7c6 e3e4 b7b5 b1c3 f7f5 f1b5 h7h5 e4f5 a7a5 f5f6 g7g5 b5c4 f8g7".split(), "Qxh5+"),
            ("advance-h", None, "c2c3 e7e5 d2d4 b8c6 e2e4 c6b8 b2b4 b8c6 a2a4 f8b4 g2g4 b4a5 h2h4".split(), None),
            ("advance-h-split", None, "e2e3 c7c6 e3e4 d7d5 b1c3 e7e5 c3b1 b7b5 b1c3 a7a5 f1b5 g7g5 b5a4 h7h5".split(), None),
            ("advance-g", None, "c2c3 e7e5 d2d4 b8c6 e2e4 c6b8 b2b4 b8c6 a2a4 f8b4 h2h4 b4a5 g2g4".split(), None),
            ("advance-g-split", None, "e2e3 c7c6 e3e4 d7d5 b1c3 e7e5 c3b1 b7b5 b1c3 a7a5 f1b5 h7h5 b5a4 g7g5".split(), None),
            ("delay-check", None, "h2h4 e7e5 h4h5 f8b4 h5h6 d8g5 e2e3 g5d8 h6g7".split(), "Bxd2+"),
            ("delay-check-split", None, "e2e3 h7h5 e3e4 h5h4 f1b5 h4h3 d1g4 e7e6 g4d1 h3g2".split(), "Bxd7+"),
            ("delay-recapture", None, "h2h4 e7e5 h4h5 f8b4 h5h6 d8g5 e2e3 g5d8 h6g7 b4d2".split(), "Bxd2"),
            ("delay-recapture-split", None, "e2e3 h7h5 e3e4 h5h4 f1b5 h4h3 d1g4 e7e6 g4d1 h3g2 b5d7".split(), "Bxd7"),
            ("delay-rook", None, "h2h4 e7e5 h4h5 f8b4 h5h6 d8g5 e2e3 g5d8 h6g7 b4d2 c1d2 g8f6".split(), "gxh8=Q+"),
            ("delay-rook-split", None, "e2e3 h7h5 e3e4 h5h4 f1b5 h4h3 d1g4 e7e6 g4d1 h3g2 b5d7 c8d7 g1f3".split(), "gxh1=Q+"),
            ("delay-capture", None, "h2h4 e7e5 h4h5 f8b4 h5h6".split(), "Nxh6"),
            ("delay-capture-split", None, "e2e3 h7h5 e3e4 h5h4 f1b5 h4h3".split(), "Nxh3"),
            ("delay-clock-9", None, "h2h4 e7e5 g1h3 f8b4 h4h5 d8f6 h5h6 g8h6 e2e3".split(), None),
            ("delay-clock-9-split", None, "e2e3 h7h5 e3e4 g8h6 f1b5 h5h4 d1f3 h4h3 g1h3 e7e6".split(), None),
            ("delay-clock-6", None, "e2e3 e7e5 h2h4 f8b4 h4h5 d8f6 h5h6 g8h6 g1h3".split(), None),
            ("delay-clock-6-split", None, "e2e3 e7e6 e3e4 h7h5 f1b5 h5h4 d1f3 h4h3 g1h3 g8h6".split(), None),
            ("redirect-four", None, "b1a3 e7e5 e2e3 f8b4 d1f3 b8c6 f3d5 e5e4 f2f4".split(), "Qh4+"),
            ("redirect-four-check", None, "b1a3 e7e5 e2e3 f8b4 d1f3 b8c6 f3d5 e5e4 f2f4 d8h4".split(), None),
            ("redirect-three", None, "b1a3 e7e5 e2e3 f8b4 d1f3 b8c6 f3d5 e5e4 f2f3".split(), "Qh4+"),
            ("redirect-three-check", None, "b1a3 e7e5 e2e3 f8b4 d1f3 b8c6 f3d5 e5e4 f2f3 d8h4".split(), None),
            ("redirect-capture", None, "b1a3 e7e5 e2e3 f8b4 d1f3 b8c6 f3d5 e5e4 f2f4 e4f3".split(), None),
            ("redirect-queen-f3", None, "a2a4 e7e5 a1a3 f8b4 c2c3 b4f8 b2b4 b8c6 h2h3 c6b8 f2f3".split(), "Qh4+"),
            ("redirect-queen-f3-split", None, "e2e3 a7a5 e3e4 a8a6 f1b5 c7c6 b5f1 b7b5 b1c3 h7h6 c3b1 f7f6".split(), "Qh5+"),
            ("redirect-queen-f4", None, "a2a4 e7e5 a1a3 f8b4 c2c3 b4f8 b2b4 b8c6 h2h3 c6b8 f2f4".split(), "Qh4+"),
            ("redirect-queen-f4-split", None, "e2e3 a7a5 e3e4 a8a6 f1b5 c7c6 b5f1 b7b5 b1c3 h7h6 c3b1 f7f5".split(), "Qh5+"),
            ("follow-taken", None, "e2e4 e7e5 e1e2 b8c6 d2d4 f8b4 e2f3 c6d4 f3g4 d7d5 g4g3".split(), "Qf6"),
            ("follow-taken-split", None, "e2e3 e7e5 e3e4 e8e7 b1c3 d7d5 f1b5 e7f6 c3d5 f6g5 d2d4 g5g6".split(), "Qf3"),
            ("follow-short", None, "e2e4 e7e5 e1e2 b8c6 d2d3 f8b4 e2f3 c6d4 f3g4 d7d5 g4g3".split(), "Qf6"),
            ("follow-short-split", None, "e2e3 e7e5 e3e4 e8e7 b1c3 d7d6 f1b5 e7f6 c3d5 f6g5 d2d4 g5g6".split(), "Qf3"),
            ("follow-short-same", None, "e2e4 e7e5 e1e2 b8c6 d2d3 f8b4 e2f3 c6d4 f3g4 d7d5 g4g3 d8f6 h2h4".split(), None),
            ("follow-short-same-split", None, "e2e3 e7e5 e3e4 e8e7 b1c3 d7d6 f1b5 e7f6 c3d5 f6g5 d2d4 g5g6 d1f3 h7h5".split(), None),
            ("follow-wing", None, "e2e4 e7e5 e1e2 b8c6 h2h4 f8b4 e2f3 c6d4 f3g4 d7d5 g4g3".split(), "Qf6"),
            ("follow-wing-split", None, "e2e3 e7e5 e3e4 e8e7 b1c3 h7h5 f1b5 e7f6 c3d5 f6g5 d2d4 g5g6".split(), "Qf3"),
            ("follow-wing-same", None, "e2e4 e7e5 e1e2 b8c6 h2h4 f8b4 e2f3 c6d4 f3g4 d7d5 g4g3 d8f6 d2d3".split(), None),
            ("follow-wing-same-split", None, "e2e3 e7e5 e3e4 e8e7 b1c3 h7h5 f1b5 e7f6 c3d5 f6g5 d2d4 g5g6 d1f3 d7d6".split(), None),
            ("chain-start", None, "c2c4 e7e5 c4c5 f8c5 g1f3 c5f2 e1f2 d8f6 a2a3 b8c6 f2g3".split(), "Qf4+"),
            ("chain-start-split", None, "e2e3 c7c5 e3e4 c5c4 f1c4 g8f6 c4f7 e8f7 d1f3 a7a6 b1c3 f7g6".split(), "Qf5+"),
            ("chain-again", None, "c2c4 e7e5 c4c5 f8c5 g1f3 c5f2 e1f2 d8f6 a2a3 b8c6 f2g3 f6f4 g3f2 f4f6".split(), "Kg3"),
            ("chain-again-split", None, "e2e3 c7c5 e3e4 c5c4 f1c4 g8f6 c4f7 e8f7 d1f3 a7a6 b1c3 f7g6 f3f5 g6f7 f5f3".split(), "Kg6"),
            ("chain-mate", None, "c2c4 e7e5 c4c5 f8c5 g1f3 c5f2 e1f2 d8f6 a2a3 b8c6 f2g3 f6f4 g3h3 d7d5 g2g4".split(), "Qxg4#"),
            ("chain-mate-split", None, "e2e3 c7c5 e3e4 c5c4 f1c4 g8f6 c4f7 e8f7 d1f3 a7a6 b1c3 f7g6 f3f5 g6h6 d2d4 g7g5".split(), "Qxg5#"),
            ("chain-taken", None, "e2e4 e7e5 e1e2 b8c6 d2d4 f8b4 e2f3 c6d4 f3g4 d7d5".split(), "Kg3"),
            ("chain-taken-split", None, "e2e3 e7e5 e3e4 e8e7 b1c3 d7d5 f1b5 e7f6 c3d5 f6g5 d2d4".split(), "Kg6"),
            ("chain-short", None, "e2e4 e7e5 e1e2 b8c6 d2d3 f8b4 e2f3 c6d4 f3g4 d7d5".split(), "Kg3"),
            ("chain-short-split", None, "e2e3 e7e5 e3e4 e8e7 b1c3 d7d6 f1b5 e7f6 c3d5 f6g5 d2d4".split(), "Kg6"),
            ("chain-wing", None, "e2e4 e7e5 e1e2 b8c6 h2h4 f8b4 e2f3 c6d4 f3g4 d7d5".split(), "Kg3"),
            ("chain-wing-split", None, "e2e3 e7e5 e3e4 e8e7 b1c3 h7h5 f1b5 e7f6 c3d5 f6g5 d2d4".split(), "Kg6"),
            ("script-straight", None, "e2e3 e7e5 e1e2 f8b4 a2a3 b4f8 e2d3 e5e4 d3d4 d8h4 c2c3".split(), "d5"),
            ("script-straight-split", None, "e2e3 e7e6 e3e4 e8e7 f1b5 a7a6 b5f1 e7d6 e4e5 d6d5 d1h5 c7c6".split(), "d4"),
            ("script-via-c4", None, "e2e3 e7e5 e1e2 f8b4 c2c3 b4f8 e2d3 e5e4 d3c4 d8h4 c4d4".split(), "d5"),
            ("script-via-c4-split", None, "e2e3 e7e6 e3e4 e8e7 f1b5 c7c6 b5f1 e7d6 e4e5 d6c5 d1h5 c5d5".split(), "d4"),
            ("third-queen", None, "f2f4 e7e5 g1f3 f8b4 f4f5 b4e7 f5f6 e7b4 f6g7".split(), "Qh4+"),
            ("third-queen-split", None, "e2e3 f7f5 e3e4 g8f6 f1b5 f5f4 b5e2 f4f3 e2b5 f3g2".split(), "Qh5+"),
            ("third-bishop", None, "f2f4 e7e5 g1f3 f8b4 f4f5 b4e7 f5f6 e7b4 f6g7 d8h4 f3h4".split(), "Bxd2+"),
            ("third-bishop-split", None, "e2e3 f7f5 e3e4 g8f6 f1b5 f5f4 b5e2 f4f3 e2b5 f3g2 d1h5 f6h5".split(), "Bxd7+"),
            ("third-knight", None, "f2f4 e7e5 g1f3 f8b4 f4f5 b4e7 f5f6 e7b4 f6g7 b4d2 c1d2".split(), "Qh4+"),
            ("third-knight-split", None, "e2e3 f7f5 e3e4 g8f6 f1b5 f5f4 b5e2 f4f3 e2b5 f3g2 b5d7 c8d7".split(), "Qh5+"),
            ("third-final", None, "f2f4 e7e5 g1f3 f8b4 f4f5 b4e7 f5f6 e7b4 f6g7 b4d2 c1d2 d8h4 f3h4".split(), None),
            ("third-final-split", None, "e2e3 f7f5 e3e4 g8f6 f1b5 f5f4 b5e2 f4f3 e2b5 f3g2 b5d7 c8d7 d1h5 f6h5".split(), None),
            ("third-early", None, "f2f4 e7e5 g1f3 f8b4 f4f5 b4e7 f5f6".split(), "Nxf6"),
            ("third-early-split", None, "e2e3 f7f5 e3e4 g8f6 f1b5 f5f4 b5e2 f4f3".split(), "Nxf3"),
            ("third-one", None, "f2f4 e7e5 g2g3 f8b4 f4f5 b4e7 f5f6 g8f6 g1f3".split(), None),
            ("third-one-split", None, "e2e3 f7f5 e3e4 g7g6 f1b5 f5f4 b5e2 f4f3 g1f3 g8f6".split(), None),
            ("third-zero", None, "f2f4 e7e5 g1f3 f8b4 f4f5 b4e7 f5f6 g8f6 g2g3".split(), None),
            ("third-zero-split", None, "e2e3 f7f5 e3e4 g8f6 f1b5 f5f4 b5e2 f4f3 g1f3 g7g6".split(), None),
            ("compel-four", None, "c2c3 e7e5 e2e4 b8c6 h2h4 c6b8 b2b4 b8c6 a2a4 f8b4 g2g4".split(), None),
            ("compel-four-split", None, "e2e3 c7c6 e3e4 e7e5 b1c3 h7h5 c3b1 b7b5 b1c3 a7a5 f1b5 g7g5".split(), None),
            ("compel-knight", None, "a2a3 e7e5 d2d4 b8c6 h2h4 d8f6 e2e4 f6d8 c2c4 c6d4 f2f4".split(), None),
            ("compel-knight-split", None, "e2e3 a7a6 e3e4 d7d5 b1c3 h7h5 d1f3 e7e5 f3d1 c7c5 c3d5 f7f5".split(), None),
            ("compel-end", None, "a2a3 e7e5 c2c3 b8c6 e2e4 d8h4 g2g4 h4d8 a3a4 c6b8 f2f4 d8h4 e1e2 d7d5 g1f3 h4g4 d1e1 g4f3 e2f3 c8g4 f3g4 g8f6 g4h3".split(), None),
            ("compel-end-split", None, "e2e3 a7a6 e3e4 c7c6 b1c3 e7e5 d1h5 g7g5 h5d1 a6a5 c3b1 f7f5 d1h5 e8e7 d2d4 g8f6 h5g5 d8e8 g5f6 e7f6 c1g5 f6g5 g1f3 g5h6".split(), None),
            ("rejoin-target-split", None, "e2e3 a7a6 e3e4 c7c6 b1c3 e7e5 d1h5 g7g5 h5d1 a6a5 c3b1 f7f5 d1h5 e8e7".split(), None),
            ("rejoin-start-split", None, "e2e3 c7c6 e3e4 g7g5 b1c3 c6c5 f1b5 c5c4 c3b1 d8b6 b5c4 b6d8".split(), "c4f7"),
            ("rejoin-check", None, "c2c3 e7e5 g2g4 b8c6 c3c4 f8b4 c4c5 c6b8 d1b3 b4c5 b3d1 c5f2 e1f2 d8h4".split(), "f2g2"),
            ("rejoin-check-split", None, "e2e3 c7c6 e3e4 g7g5 b1c3 c6c5 f1b5 c5c4 c3b1 d8b6 b5c4 b6d8 c4f7 e8f7 d1h5".split(), "f7g7"),
            ("rejoin-capture", None, "c2c3 e7e5 g2g4 b8c6 c3c4 f8b4 c4c5 c6b8 d1b3 b4c5 b3d1 c5f2 e1f2 d8h4 f2g2 h4g4".split(), "g2f2"),
            ("rejoin-capture-split", None, "e2e3 c7c6 e3e4 g7g5 b1c3 c6c5 f1b5 c5c4 c3b1 d8b6 b5c4 b6d8 c4f7 e8f7 d1h5 f7g7 h5g5".split(), "g7f7"),
            ("rejoin-repeat", None, "c2c3 e7e5 g2g4 b8c6 c3c4 f8b4 c4c5 c6b8 d1b3 b4c5 b3d1 c5f2 e1f2 d8h4 f2g2 h4g4 g2f2 g4h4 f2g2 h4g4".split(), "g2f2"),
            ("rejoin-repeat-split", None, "e2e3 c7c6 e3e4 g7g5 b1c3 c6c5 f1b5 c5c4 c3b1 d8b6 b5c4 b6d8 c4f7 e8f7 d1h5 f7g7 h5g5 g7f7 g5h5 f7g7 h5g5".split(), "g7f7"),
            ("guide-pawn", None, "e2e3 e7e5 e1e2 f8b4 f2f3 d8h4 e2d3 e5e4 d3d4".split(), "d7d5"),
            ("guide-pawn-split", None, "e2e3 e7e6 e3e4 e8e7 f1b5 f7f6 d1h5 e7d6 e4e5 d6d5".split(), "d2d4"),
            ("guide-queen", None, "e2e3 e7e5 e1e2 f8b4 d1e1 d8h4 e2d3 e5e4 d3d4".split(), "d7d5"),
            ("guide-queen-split", None, "e2e3 e7e6 e3e4 e8e7 f1b5 d8e8 d1h5 e7d6 e4e5 d6d5".split(), "d2d4"),
            ("unavoidable-promotion", None, "b1c3 e7e5 h2h4 f8b4 h4h5 d8g5 h5h6 g5d8 h6g7".split(), None),
            ("unavoidable-promotion-split", None, "e2e3 b8c6 e3e4 h7h5 f1b5 h5h4 d1g4 h4h3 g4d1 h3g2".split(), None),
            ("loop-direct", None, loop, "Qc1+"),
            ("loop-split", None, "e3 c6 e4 Qa5 Nc3 d6 Bc4 Bg4 Qxg4 c5".split(), "Qc8+"),
            ("loop-first", None, first, "Qd1"),
            ("loop-again", None, first + "Qd1 Qc3+ Qd2 Qa1+".split(), "Qd1"),
            ("family-push", None, "e3 e5 b4 Bxb4 Ke2 Nc6 Kf3 e4+ Kf4".split(), "d5"),
            ("family-split", None, "e3 e6 e4 b5 Bxb5 Ke7 Nc3 Kf6 e5+ Kf5".split(), "d4"),
            ("return-earlier", None, queen_exit + ["Kf1", "Qxg4"], None),
            ("return-queen", None, queen_exit + ["g5", "Qxg5", "Kf1"], "Qg4"),
            ("return-later", None, queen_exit + ["g5", "Qxg5", "Kf1", "Qg4"], None),
            ("return-knight", None, "d4 e5 Kd2 Bb4+ Kd3 e4+ Kc4 Qe7 Nd2".split(), "Nc6"),
            ("run-threat", None, threat, "Nxg4"),
            ("run-threat-split", None, threat_split, "Nxg5"),
            ("run-knight", None, threat + ["Nxg4"], None),
            ("run-knight-split", None, threat_split + ["Nxg5"], None),
            ("run-start", None, "e3 e5 Ke2 Bb4 e4 Nc6 Kd3 d5 Ne2".split(), "dxe4+"),
            ("run-start-split", None, "e3 e6 e4 Ke7 Bb5 e5 Nc3 Kd6 d4 Ne7".split(), "dxe5+"),
            ("run-escape", None, "e4 e5 Ke2 Nc6 b3 Bb4 Ke3 Nf6 Be2".split(), None),
            ("run-escape-split", None, "e3 e5 e4 Ke7 Nc3 b6 Bb5 Ke6 Nf3 Be7".split(), None),
            ("split-direct", None, "e2e4 d7d5".split(), None),
            ("split-delayed", None, "d2d3 e7e5 d3d4".split(), None),
            ("split-trap-direct", None,
             "e2e4 d7d5 d1h5 d5e4 g1f3 e4f3 f1c4 f3g2".split(), "c4f7"),
            ("split-trap-delayed", None,
             "d2d3 e7e5 d3d4 d8h4 d4e5 g8f6 e5f6 f8c5 f6g7".split(), "c5f2"),
            ("queen-counter-black", None, "d2d3 d7d5 e1d2 c7c6 d2c3 e7e6 d1d2".split(), "d8a5"),
            ("queen-counter-white", None, "d2d3 d7d6 d3d4 e8d7 c2c3 d7c6 e2e3 d8d7".split(), "d1a4"),
            ("finish-direct", None, "d2d3 e7e5 c1f4 b8c6 e1d2 f8b4 d2e3 e5f4".split(), "e3f4"),
            ("combine-direct", None, "b1c3 e7e5 f2f4 f8b4 e1f2 d8h4 f2e3 h4f4".split(), "e3d3"),
            ("combine-split", None, "e2e3 b8c6 e3e4 f7f5 f1b5 e8f7 d1h5 f7e6 h5f5".split(), "e6d6"),
            ("quiet-f-direct", None, "f2f4 e7e5 g1f3 f8b4 e1f2 b4c5 f2g3 e5f4".split(), "g3h3"),
            ("quiet-f-split", None, "e2e3 f7f5 e3e4 g8f6 f1b5 e8f7 b5c4 f7g6 e4f5".split(), "g6h6"),
            ("quiet-d-direct", None, "d2d4 e7e5 e1d2 f8b4 d2e3 d8g5 e3f3 g5f5".split(), "f3g3"),
            ("quiet-d-split", None, "e2e3 d7d5 e3e4 e8d7 f1b5 d7e6 d1g4 e6f6 g4f4".split(), "f6g6"),
            ("escape-f4", None, "d2d4 e7e5 e1d2 f8b4 d2d3 e5e4 d3e3 d8g5".split(), "f2f4"),
            ("escape-f5", None, "e2e3 d7d5 e3e4 e8d7 f1b5 d7d6 e4e5 d6e6 d1g4".split(), "f7f5"),
            ("escape-ep", None, "d2d4 e7e5 e1d2 f8b4 d2d3 e5e4 d3e3 d8g5 f2f4".split(), "e4f3"),
            ("escape-ep-split", None, "e2e3 d7d5 e3e4 e8d7 f1b5 d7d6 e4e5 d6e6 d1g4 f7f5".split(), "e5f6"),
            ("escape-check", None, "d2d4 e7e5 e1d2 f8b4 d2d3 e5e4 d3e3 d8g5 e3e4".split(), "d7d5"),
            ("escape-check-split", None, "e2e3 d7d5 e3e4 e8d7 f1b5 d7d6 e4e5 d6e6 d1g4 e6e5".split(), "d2d4"),
            ("share-f3", None, "a2a3 e7e5 b2b4 b8c6 f2f3 f8b4 c1b2 d8h4".split(), "g2g3"),
            ("share-f4", None, "a2a3 e7e5 b2b4 b8c6 f2f4 f8b4 c1b2 d8h4".split(), "g2g3"),
            ("share-source", None, "a2a3 e7e5 b2b4 b8c6 c1b2 d8h4 g2g3 f8b4".split(), "f2f4"),
            ("share-block", None, "a2a3 e7e5 b2b4 b8c6 f2f4 f8b4 c1b2 d8h4 g2g3".split(), None),
            ("share-push", None, "a2a3 e7e5 b2b4 b8c6 c1b2 d8h4 g2g3 f8b4 f2f4".split(), None),
            ("share-f5", None, "e2e3 a7a6 e3e4 b7b5 b1c3 f7f5 f1b5 c8b7 d1h5".split(), "g7g6"),
            ("share-mirror", None, "e2e3 a7a6 e3e4 b7b5 b1c3 c8b7 d1h5 g7g6 f1b5".split(), "f7f5"),
            ("circuit-f5", None, "d2d3 e7e5 e1d2 f8b4 d2e3 d8g5 e3f3 g5f5".split(), "f3g3"),
            ("circuit-f4", None, "e2e3 d7d6 e3e4 e8d7 f1b5 d7e6 d1g4 e6f6 g4f4".split(), "f6g6"),
            ("circuit-repeat", None, "d2d3 e7e5 e1d2 f8b4 d2e3 d8g5 e3f3 g5f5 f3g3 f5g6 g3f3 g6f5".split(), "f3g3"),
            ("circuit-g5", None, "d2d3 e7e5 e1d2 f8b4 c2c3 b4f8 d2e3 d8g5".split(), "e3f3"),
            ("circuit-g4", None, "e2e3 d7d6 e3e4 e8d7 f1b5 c7c6 b5f1 d7e6 d1g4".split(), "e6f6"),
            ("overlap-a", None, "e2e3 e7e5 f1d3 f8b4 d1f3 b8c6 d3g6".split(), "h7g6"),
            ("overlap-b", None, "e2e3 e7e5 f1d3 f8b4 d3g6 d8h4 d1f3".split(), "g8f6"),
            ("overlap-short", None, "e2e3 e7e5 f1d3 f8b4 d1f3 b8c6 d3g6 c6b8".split(), "f3f7"),
            ("overlap-long", None, "e2e3 e7e5 f1d3 f8b4 d1f3 b8c6 d3g6 d8h4".split(), "f3f7"),
            ("overlap-mirror", None, "e2e3 e7e6 e3e4 f8d6 f1b5 d8f6 b1c3 d6g3 d1h5".split(), "f6f2"),
            ("cover-first", None, "b2b3 e7e5 c2c3 b8c6 b3b4 f8b4 d1c2".split(), "g8f6"),
            ("cover-second", None, "c2c3 e7e5 d1b3 b8c6 b3c2 g8f6 b2b4".split(), "f8b4"),
            ("cover-third", None, "c2c3 e7e5 d1c2 b8c6 b2b3 c6b8 b3b4".split(), "g8f6"),
            ("cover-first-return", None, "b2b3 e7e5 c2c3 b8c6 b3b4 f8b4 d1c2 g8f6".split(), None),
            ("cover-second-capture", None, "c2c3 e7e5 d1b3 b8c6 b3c2 g8f6 b2b4 f8b4".split(), None),
            ("quiet-direct", None, "d2d4 e7e5 e1d2 f8b4 d2e3 d8g5 e3f3 g5f5 f3g3 f5g6 g3f3".split(), "g8f6"),
            ("quiet-split", None, "e2e3 d7d5 e3e4 e8d7 f1b5 d7e6 d1g4 e6f6 g4f4 f6g6 f4g3 g6f6".split(), "g1f3"),
            ("finish-split", None, "e2e3 d7d6 e3e4 c8f5 b1c3 e8d7 f1b5 d7e6 e4f5".split(), "e6f5"),
            ("develop-direct", None, "d2d3 e7e5 e1d2 b8c6 c2c4 f8b4 d2c2".split(), "c6d4"),
            ("develop-pursuit", None, "g1h3 e7e5 h3g5 b8c6 c2c3 g8f6 d1b3 e8e7".split(), "b3f7"),
            ("develop-split", None, "e2e3 d7d6 e3e4 e8d7 b1c3 c7c5 f1b5 d7c7".split(), "c3d5"),
            ("perpetual-first", None, PERPETUAL, "a6c7"),
            ("perpetual-second", None, PERPETUAL + ["a6c7"], "a8b8"),
            ("perpetual-third", None, PERPETUAL + "a6c7 a8b8".split(), "c7a6"),
            ("perpetual-fourth", None, PERPETUAL + "a6c7 a8b8 c7a6".split(), "b8a8"),
            ("perpetual-mate", None, PERPETUAL + ["a2a3"], "g4f2"),
            ("queen-ka7", queen, [], "Ka7"),
            ("queen-qb7", queen, ["Ka7"], "Qb7#"),
            ("queen-qc7", shuffle, line, "Qc7+"),
            ("queen-ka8", shuffle, line + ["Qc7+"], "Ka8"),
            ("fifth-usual", None, "e2e4 g8f6 g1f3 f6g8 b1c3".split(), "b8c6"),
            ("fifth-urgent", None, "e2e4 g8f6 f1c4 f6g8 d1h5".split(), "g8h6"),
            ("fifth-king", None, "e2e4 g8f6 f1c4 f6g8 d1h5 g8h6 h5f7 h6f7 c4f7".split(), "e8f7"),
            ("fifth-block", None, "e2e4 g8f6 f1c4 f6g8 c4f7 e8f7 d1h5".split(), "g7g6"),
            ("fifth-walk", None, "e2e4 g8f6 f1c4 f6g8 c4f7 e8f7 d1h5 f7e6".split(), "h5f5"),
            ("fifth-finish", None, "e2e4 g8f6 f1c4 f6g8 c4f7 e8f7 d1h5 f7e6 h5f5 e6d6".split(), "f5d5"),
            ("fifth-mirror", None, "a2a3 e7e5 g1f3 f8c5 f3g1 c5f2 e1f2 d8h4".split(), "g2g3"),
            ("fifth-file", None, "e2e4 g8f6 f1c4 f6g8 c4f7 e8f7 d1f3".split(), "f7e8"),
            ("fifth-reverse-file", None, "a2a3 e7e5 g1f3 f8c5 f3g1 c5f2 e1f2 d8f6".split(), "f2e1"),
            ("return-black", None, "b1a3 g8f6 g1f3 f6g8 a3b1 b8c6 f3g1".split(), "c6b8"),
            ("return-white", None, "a2a3 b8a6 g1f3 a6b4 f3g1 b4c6 b1c3 c6b8".split(), "c3b1"),
            ("tempo-white", None, "e2e3 g8f6 d1f3 f6g8".split(), "f3f7"),
            ("tempo-black", None, "c2c3 e7e6 g1f3 d8f6 f3g1".split(), "f6f2"),
            ("tempo-knight", None, "b1c3 e7e6 c3b5".split(), "f8c5"),
            ("tempo-recapture", None, "b1c3 e7e6 c3b5 f8c5 b5c7".split(), "d8c7"),
            ("opening-e4", None, [], "e4"),
            ("opening-e5", None, ["e4"], "e5"),
            ("opening-after-e5", None, ["e4", "e5"], None),
            ("opening-qh5", None, "e4 f6 d4 h6".split(), "Qh5+"),
            ("opening-qxg6", None, "e4 f6 d4 h6 Qh5+ g6".split(), "Qxg6#"),
            ("knight-black", None, "e4 Nf6 Bc4 Ng8 Qh5 Nf6".split(), "Qxf7#"),
            ("knight-white", None, "Nf3 e5 Ng1 Bc5 Nf3 Qh4 Ng1".split(), "Qxf2#"),
            ("shelter-black", None, "e4 Nf6 Bc4 Ng8 Qh5 Nh6 Qxf7+".split(), "Nxf7"),
            ("shelter-white", None, "a3 e5 Nf3 Bc5 Ng1 Qh4 Nh3 Qxf2+".split(), "Nxf2"),
            ("guard-black", None,
             "b2b4 g8h6 b4b5 b8a6 e2e4 a6b8 f1c4 b8a6 g1h3 a6b8 h3g5 b8a6 d1h5 a6b8".split(), "h5f7"),
            ("guard-white", None,
             "g1h3 b7b5 b1a3 b5b4 a3b1 e7e5 b1a3 f8c5 a3b1 g8h6 b1a3 h6g4 a3b1 d8h4 b1a3".split(), "h4f2"),
            ("counter-black", None,
             "b2b4 g8h6 b4b5 b8c6 e2e4 c6b4 f1c4".split(), "b4c2"),
            ("counter-white", None,
             "g1h3 b7b5 b1c3 b5b4 c3b5 e7e5".split(), "b5c7"),
            ("exit-black", None, "b2b4 g8h6 b4b5 b8c6 e2e4 c6b4 f1c4 b4c2 d1c2".split(), None),
            ("exit-white", None, "g1h3 b7b5 b1c3 b5b4 c3b5 e7e5 b5c7 d8c7".split(), None),
            ("attack-white", None,
             "g1h3 e7e5 b1c3 f8c5 c3b5 e8f8 b5c7 g7g5 h3g5 d8f6 g5f7".split(), "c5f2"),
            ("parry-white", None,
             "g1h3 e7e5 b1c3 f8c5 c3b5 e8f8 b5c7 g7g5 h3g5 d8f6".split(), "g5h7"),
            ("attack-black", None,
             ("e2e4 g8h6 d1h5 b8c6 f1c4 c6b4 e1d1 b4c2 h5f7 h6f7 e4e5 c2a1 "
              "b2b3 a1b3 e5e6 b3c1").split(), "e6f7"),
            ("parry-black", None,
             "e2e4 g8h6 d1h5 b8c6 f1c4 c6b4 e1d1 b4c2 h5f7 h6f7 e4e5 c2a1 b2b3 a1b3 e5e6".split(), "d7e6"),
            ("corner-white", None,
             "g1h3 e7e5 b1c3 d8f6 c3b5 e8e7 b5c7 g7g5 h3g5 b8a6 g5f7 a6c5 c7a8 c5e4".split(), "f2f3"),
            ("detour-black", None,
             ("e2e4 g8h6 d1h5 b8c6 f1c4 c6b4 e1e2 b4c2 c4f7 h6f7 h5h7 c2a1 "
              "h7g6 h8h2 g1f3 h2g2 f3e5 g2f2 e2e3").split(), "a1b3"),
            ("remove-rook", None,
             ("e2e4 g8h6 d1h5 b8c6 f1c4 c6b4 e1e2 b4c2 c4f7 h6f7 h5h7 c2a1 "
              "h7g6 h8h2 g1f3 h2g2 f3e5 g2f2 e2e3 a1b3").split(), "e3f2"),
            ("corner-black", None,
             ("e2e4 g8h6 d1h5 b8c6 f1c4 c6b4 e1e2 b4c2 c4f7 h6f7 h5h7 c2a1 "
              "h7g6 h8h2 g1f3 h2g2 f3e5 g2f2 e2e3 a1b3 e3f2").split(), "b3c1"),
            ("entry-white", None,
             "e2e4 g8h6 f1c4 b8c6 g1h3".split(), "d7d5"),
            ("entry-black", None,
             "g1h3 e7e5 b1c3 f8c5".split(), "d2d4"),
            ("entry-mate-white", None,
             "e2e4 g8h6 f1c4 b8c6 g1h3 a8b8 h3g5 b8a8 d1h5 a8b8 h5f7 h6f7".split(), "c4f7"),
            ("entry-mate-black", None,
             "g1h3 e7e5 b1c3 f8c5 a1b1 g8h6 b1a1 h6g4 a1b1 d8h4 b1a1 h4f2 h3f2".split(), "c5f2"),
            ("entry-slow-white", None,
             "e2e3 g8h6 f1c4 b8c6 g1f3 a8b8 f3g5 b8a8 d1h5 a8b8 h5f7 h6f7".split(), "c4f7"),
            ("entry-slow-black", None,
             "g1h3 e7e6 b1c3 f8c5 a1b1 g8f6 b1a1 f6g4 a1b1 d8h4 b1a1 h4f2 h3f2".split(), "c5f2"),
            ("entry-delay-white", None,
             "c2c3 g8h6 e2e3 b8c6 g1h3 a8b8 h3g5 b8a8 f1c4 a8b8 d1h5 b8a8 h5f7 h6f7".split(), "c4f7"),
            ("entry-delay-black", None,
             "g1h3 e7e6 b1c3 c7c6 a1b1 g8h6 b1a1 h6g4 a1b1 f8c5 b1a1 d8h4 a1b1 h4f2 h3f2".split(), "c5f2"),
            ("wall-choice", None, wall, "a3b4"),
            ("wall-closed", None, wall + ["a3a4"], None),
            ("wall-ep", None, delayed, "b4a3"),
            ("extracted-defense", "k7/8/8/8/P7/8/8/4K3 b - - 0 1", [], "Ka7"),
            ("start-d-pawn", "4k3/8/8/8/8/8/3P4/4K3 w - - 0 1", [], None),
            ("corner-draw", "k7/8/8/8/P7/8/8/4K3 b - - 0 1", [], "Kb8"),
            ("pawn-duel", "4k3/3p4/8/8/8/8/3P4/4K3 w - - 0 1", [], None),
            ("pawn-duel-reached", None, exchanges, None),
            ("duel-capture", None, capture, "Kxb2"),
            ("opening-start", None, [], None),
            ("start-d-pawn", "4k3/8/8/8/8/8/3P4/4K3 w - - 0 1", [], None),
            ("corner-draw", "k7/8/8/8/P7/8/8/4K3 b - - 0 1", [], "Kb8"),
            ("pawn-duel", "4k3/3p4/8/8/8/8/3P4/4K3 w - - 0 1", [], None),
            ("pawn-adjacent", "4k3/4p3/8/8/8/8/3P4/4K3 w - - 0 1", [], None),
            ("pawn-two-one", "4k3/3p4/8/8/8/8/3PP3/4K3 w - - 0 1", [], None),
            ("pawn-four", "4k3/3pp3/8/8/8/8/3PP3/4K3 w - - 0 1", [], None),
            ("pawn-six", "4k3/2ppp3/8/8/8/8/2PPP3/4K3 w - - 0 1", [], None),
            ("pawn-start", pawns, [], None),
        ]:
            checked.add(name)
            with self.subTest(name=name):
                expected = (ROOT / path_for(name)).read_text(encoding="utf-8")
                self.assertEqual(render(fen, moves, arrow, fresh=True), expected)

        for name, moves, arrow, clock in arrival_examples():
            checked.add(name)
            with self.subTest(name=name):
                expected = (ROOT / path_for(name)).read_text(encoding="utf-8")
                self.assertEqual(render(None, moves, arrow), expected)
                board = chess.Board()
                for m in moves:
                    self.assertFalse(board.is_game_over())
                    board.push_uci(m)
                self.assertEqual(board.halfmove_clock, clock)
                self.assertFalse(board.can_claim_draw())
                self.assertEqual(board.is_repetition(2), clock == 98)
                board.push_uci(arrow)
                self.assertTrue(board.is_check())
                self.assertFalse(board.is_repetition(2))
                if "reset" in name:
                    self.assertEqual(board.halfmove_clock, 0)
                    self.assertFalse(board.can_claim_draw())
                else:
                    self.assertEqual(board.halfmove_clock, clock + 1)
                    self.assertFalse(board.is_fifty_moves())
                    self.assertEqual(board.can_claim_fifty_moves(), clock == 98)
                    self.assertEqual(board.legal_moves.count(), 1)
                    board.push_san("Kc2" if board.turn else "Kc7")
                    self.assertFalse(board.is_repetition(2))
                    self.assertEqual(board.halfmove_clock, clock + 2)

        self.check_bound_examples(checked)
        self.assertEqual(checked, {p.stem for p in (ROOT / "docs/boards").glob("*.svg")})

    def check_bound_examples(self, checked):
        # The bound tables and the larger endings arrive in separate PRs.
        guide = ROOT / "BOUNDS.md"
        if not guide.exists():
            return
        text = guide.read_text(encoding="utf-8")
        for name, fen, moves, arrow in [
            ("bound-win", "8/k7/2K5/8/8/8/7Q/8 w - - 97 90", [], "Qc7+"),
            ("bound-hold", "8/k7/2K5/8/8/8/7Q/8 w - - 98 90", ["Qc7+"], "Ka8"),
            ("ending-queen-longest", "8/8/8/5k2/8/8/1Q6/K7 w - - 0 1", [], None),
            ("ending-rook-longest", "8/8/8/8/8/2k5/1R6/K7 w - - 0 1", [], None),
        ]:
            path = path_for(name)
            if path.as_posix() in text or (ROOT / path).exists():
                checked.add(name)
                with self.subTest(name=name):
                    expected = (ROOT / path).read_text(encoding="utf-8")
                    self.assertEqual(render(fen, moves, arrow, fresh=True), expected)

    def test_history_and_arrow(self):
        fen = "k7/2Q5/2K5/8/8/8/8/8 w - - 91 87"
        line = "Qh2 Ka7 Qc7+ Ka8 Qh2 Ka7 Qc7+".split()
        self.assertIn("Occurrences ?", render(fen, line))
        svg = render(fen, line, "Ka8", fresh=True)
        self.assertIn("Occurrences 2.", svg)
        self.assertIn("8/k1Q5/2K5/8/8/8/8/8 b - - 98 90", svg)
        self.assertIn("Occurrences 3.", render(fen, line + ["Ka8"], fresh=True))
        self.assertTrue(markdown(svg, "board.svg").endswith("Arrow Ka8.](board.svg)"))

    def test_opening_and_special_moves(self):
        start = render()
        self.assertIn("White to move", start)
        self.assertIn("Occurrences 1.", start)
        self.assertEqual(len(ET.fromstring(start).findall(f".//{{{SVG}}}use")), 32)
        after = render(moves=["e2e4"])
        self.assertIn("b KQkq e3 0 1", after)
        self.assertIn("b kq - 5 4", render(moves="e4 e5 Nf3 Nc6 Bc4 Nf6 O-O".split()))
        self.assertIn("Q6k/8/8/8/8/8/8/7K b", render(
            "7k/P7/8/8/8/8/8/7K w - - 0 1", ["a7a8q"]))

    def test_errors(self):
        for args in [{"fen": "8/8/8/8/8/8/8/8"}, {"fen": "8/8/8/8/8/8/8/8 w - - 0 1"},
                     {"moves": ["e5"]}, {"arrow": "e2e5"}, {"arrow": "0000"}]:
            with self.subTest(args=args), self.assertRaises(ValueError):
                render(**args)
        with self.assertRaises(ValueError):
            path_for("../outside")


if __name__ == "__main__":
    unittest.main()

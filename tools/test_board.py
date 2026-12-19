# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Regression tests for the PR boards. Run with uv run tools/test_board.py."""

import unittest
from xml.etree import ElementTree as ET

from board import ROOT, SVG, markdown, path_for, render


class Boards(unittest.TestCase):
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
        for name, fen, moves, arrow in [
            ("queen-ka7", queen, [], "Ka7"),
            ("queen-qb7", queen, ["Ka7"], "Qb7#"),
            ("queen-qc7", shuffle, line, "Qc7+"),
            ("queen-ka8", shuffle, line + ["Qc7+"], "Ka8"),
            ("opening-e4", None, [], "e4"),
            ("opening-e5", None, ["e4"], "e5"),
            ("opening-after-e5", None, ["e4", "e5"], None),
            ("opening-qh5", None, "e4 f6 d4 h6".split(), "Qh5+"),
            ("opening-qxg6", None, "e4 f6 d4 h6 Qh5+ g6".split(), "Qxg6#"),
            ("knight-black", None, "e4 Nf6 Bc4 Ng8 Qh5 Nf6".split(), "Qxf7#"),
            ("knight-white", None, "Nf3 e5 Ng1 Bc5 Nf3 Qh4 Ng1".split(), "Qxf2#"),
            ("shelter-black", None, "e4 Nf6 Bc4 Ng8 Qh5 Nh6 Qxf7+".split(), "Nxf7"),
            ("shelter-white", None, "a3 e5 Nf3 Bc5 Ng1 Qh4 Nh3 Qxf2+".split(), "Nxf2"),
            ("extracted-defense", "k7/8/8/8/P7/8/8/4K3 b - - 0 1", [], "Ka7"),
            ("start-d-pawn", "4k3/8/8/8/8/8/3P4/4K3 w - - 0 1", [], None),
            ("corner-draw", "k7/8/8/8/P7/8/8/4K3 b - - 0 1", [], "Kb8"),
            ("pawn-duel", "4k3/3p4/8/8/8/8/3P4/4K3 w - - 0 1", [], None),
            ("pawn-duel-reached", None, exchanges, None),
            ("duel-capture", None, capture, "Kxb2"),
            ("pawn-two-one", "4k3/3p4/8/8/8/8/3PP3/4K3 w - - 0 1", [], None),
            ("pawn-start", pawns, [], None),
        ]:
            with self.subTest(name=name):
                expected = (ROOT / path_for(name)).read_text(encoding="utf-8")
                self.assertEqual(render(fen, moves, arrow, fresh=True), expected)

    def test_bound_examples(self):
        # The bound tables and the larger endings arrive in separate PRs.
        guide = ROOT / "BOUNDS.md"
        if not guide.exists():
            self.skipTest("No bound tables in this revision")
        text = guide.read_text(encoding="utf-8")
        for name, fen, moves, arrow in [
            ("bound-win", "8/k7/2K5/8/8/8/7Q/8 w - - 97 90", [], "Qc7+"),
            ("bound-hold", "8/k7/2K5/8/8/8/7Q/8 w - - 98 90", ["Qc7+"], "Ka8"),
            ("ending-queen-longest", "8/8/8/5k2/8/8/1Q6/K7 w - - 0 1", [], None),
            ("ending-rook-longest", "8/8/8/8/8/2k5/1R6/K7 w - - 0 1", [], None),
        ]:
            path = path_for(name)
            if path.as_posix() in text or (ROOT / path).exists():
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

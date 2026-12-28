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
        for name, fen, moves, arrow in [
            ("queen-ka7", queen, [], "Ka7"),
            ("queen-qb7", queen, ["Ka7"], "Qb7#"),
            ("queen-qc7", shuffle, line, "Qc7+"),
            ("queen-ka8", shuffle, line + ["Qc7+"], "Ka8"),
            ("opening-e4", None, [], "e4"),
            ("opening-e5", None, ["e4"], "e5"),
            ("opening-after-e5", None, ["e4", "e5"], None),
            ("opening-start", None, [], None),
            ("start-d-pawn", "4k3/8/8/8/8/8/3P4/4K3 w - - 0 1", [], None),
            ("corner-draw", "k7/8/8/8/P7/8/8/4K3 b - - 0 1", [], "Kb8"),
            ("pawn-duel", "4k3/3p4/8/8/8/8/3P4/4K3 w - - 0 1", [], None),
            ("pawn-adjacent", "4k3/4p3/8/8/8/8/3P4/4K3 w - - 0 1", [], None),
            ("pawn-two-one", "4k3/3p4/8/8/8/8/3PP3/4K3 w - - 0 1", [], None),
            ("pawn-four", "4k3/3pp3/8/8/8/8/3PP3/4K3 w - - 0 1", [], None),
            ("pawn-six", "4k3/2ppp3/8/8/8/8/2PPP3/4K3 w - - 0 1", [], None),
            ("pawn-start", pawns, [], None),
            ("region-safe-a", "8/8/3K4/3p4/2k5/4P3/8/8 b - - 0 1", [], None),
            ("region-safe-b", "8/3p4/3K4/8/2kP4/8/8/8 b - - 0 1", [], None),
            ("region-mixed", "8/8/3K4/3p4/2kP4/8/8/8 b - - 0 1", [], "Kxd4"),
            ("corner-one", "8/8/8/8/p7/1k6/8/K4b2 w - - 0 1", [], "Kb1"),
            ("corner-crowd", "2b3b1/3b4/8/p7/p7/1k6/8/K7 w - - 0 1", [], "Kb1"),
            ("corner-trap", "8/8/8/1q6/p7/P7/8/K1k5 w - - 0 1", [], "Ka2"),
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

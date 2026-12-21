"""Small counterexamples for the independent opening checks."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import chess

from develop import balanced, recovers
from returns import audit, independent


class MaterialTests(unittest.TestCase):
    def test_promotion_swings(self):
        # The second capture gains a queen and promotes in the same move.
        for fen in ("7k/P7/8/8/8/8/8/7K w - - 0 1", "1q5k/P7/8/8/8/8/8/7K w - - 0 1"):
            with self.subTest(fen=fen):
                board = chess.Board(fen)
                self.assertFalse(balanced(board))
                self.assertEqual(board.fen(), fen)

    def test_promotion_recapture(self):
        # A recapturing pawn can gain more than the piece it takes.
        board = chess.Board("7k/8/8/8/8/8/1p4R1/N6K b - - 0 1")
        self.assertTrue(recovers(board, chess.A1))


class ReturnTests(unittest.TestCase):
    def test_independent_needs_an_actual_defense(self):
        with TemporaryDirectory() as root:
            path = Path(root) / "holds.txt"
            for lines in ("", "e2e4\n", "\n"):
                path.write_text(lines, encoding="utf-8")
                with self.assertRaises(ValueError):
                    independent(path)

    def test_local_rows_and_roots(self):
        with TemporaryDirectory() as root:
            folder = Path(root)
            for suffix in ("-revised.tsv", "-circuits.tsv"):
                (folder / ("test" + suffix)).touch()
            links = folder / "test-links.tsv"
            good = "White\tlocal\t0\te2e4 e7e5\n"
            for rows, reason in ((good, "root"), (good * 2, "Duplicate"),
                                 (good.replace("White", "Black"), "Invalid"),
                                 (good.replace("local", "other"), "Invalid"),
                                 (good.replace(" e7e5", ""), "turn"),
                                 (good.replace("0", "1"), "clock")):
                with self.subTest(rows=rows):
                    links.write_text(rows, encoding="utf-8")
                    with self.assertRaisesRegex(ValueError, reason):
                        audit(folder, "test", set())


if __name__ == "__main__":
    unittest.main()

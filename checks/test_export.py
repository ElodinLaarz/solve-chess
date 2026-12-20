"""Check what `lake exe endings --export` does to the folder it is given.

Run `lake build endings` first, then `python3 checks/test_export.py -v` from
the repository root. The last test also runs `lake build`. It writes
`Certs/ExportSmoke` in the repository and removes it again.
"""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
EXE = ROOT / ".lake" / "build" / "bin" / ("endings.exe" if os.name == "nt" else "endings")

# Black holds king against king and a-pawn. The defense has 183 entries
# and its export has two checking modules, C0 and C1.
CORNER = ["--from", "k7/8/8/8/P7/8/8/4K3 b", "--hold-for", "black"]
# Black holds king against king and b-pawn. The defense has 5 entries and
# its export has one checking module.
TINY = ["--from", "8/8/8/8/2k5/8/1P6/7K b", "--hold-for", "black"]
# The same defense with the colors swapped, which writes Black's side.
TINY_BLACK = ["--from", "7k/1p6/8/2K5/8/8/8/8 w", "--hold-for", "white"]
# Searches that find no certificate. Bare kings give White no win, and
# Black finds no defense here once White has a queen.
NO_WIN = ["--from", "4k3/8/8/8/8/8/8/4K3 w", "--win-for", "white"]
NO_HOLD = ["--from", "k7/2Q5/2K5/8/8/8/8/8 w", "--hold-for", "black"]
# Runs over the family of king and queen against king, with one start.
# The first start has pawns and lies outside the family. The second lies
# in it, and Black has only a king throughout.
OUTSIDE = ["Q", "--start", "4k3/3p4/8/8/8/8/3P4/4K3 w"]
QUEEN = ["Q", "--start", "8/8/8/5k2/8/8/1Q6/K7 w"]


def endings(args, cwd):
    return subprocess.run(
        [str(EXE), *args], cwd=cwd, capture_output=True, text=True, encoding="utf-8", errors="replace"
    )


def tree(root):
    """Every file below `root` with its bytes."""
    root = Path(root)
    return {p.relative_to(root).as_posix(): p.read_bytes() for p in sorted(root.rglob("*")) if p.is_file()}


class Export(unittest.TestCase):
    def setUp(self):
        self.assertTrue(EXE.exists(), f"build the solver first, {EXE} is missing")
        self.scratch = tempfile.TemporaryDirectory()
        # Runs start one level down, so that a path with `..` stays in scratch.
        self.top = Path(self.scratch.name)
        self.root = self.top / "package"
        self.root.mkdir()

    def tearDown(self):
        self.scratch.cleanup()

    def export(self, search, folder="Certs/Case"):
        return endings([*search, "--export", folder], self.root)

    def test_file_of_another_kind_stops_the_export(self):
        side = self.root / "Certs" / "Case" / "White"
        side.mkdir(parents=True)
        (side / "notes.txt").write_text("keep me\n")
        (side.parent / "White.lean").write_text("-- written by hand\n")
        before = tree(self.top)
        result = self.export(TINY)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("nothing under Certs/Case was changed", result.stderr)
        self.assertEqual(tree(self.top), before)

    def test_module_written_by_hand_stops_the_export(self):
        for place in ["Certs/Case/White.lean", "Certs/Case/White/C0.lean", "Certs/Case/White/Data.lean"]:
            with self.subTest(place=place):
                shutil.rmtree(self.root / "Certs", ignore_errors=True)
                mine = self.root / place
                mine.parent.mkdir(parents=True)
                mine.write_text("theorem mine : True := trivial\n")
                before = tree(self.top)
                self.assertNotEqual(self.export(TINY).returncode, 0)
                self.assertEqual(tree(self.top), before)

    def test_refresh_removes_only_what_the_last_export_left(self):
        self.assertEqual(self.export(CORNER).returncode, 0)
        self.assertIn("package/Certs/Case/White/C1.lean", tree(self.top))
        self.assertEqual(self.export(TINY).returncode, 0)
        with tempfile.TemporaryDirectory() as other:
            self.assertEqual(endings([*TINY, "--export", "Certs/Case"], other).returncode, 0)
            self.assertEqual(tree(self.root), tree(other))
        self.assertNotIn("package/Certs/Case/White/C1.lean", tree(self.top))

    def test_search_without_a_certificate_fails_and_keeps_the_files(self):
        self.assertEqual(self.export(TINY).returncode, 0)
        before = tree(self.top)
        for search in [NO_WIN, NO_HOLD, [*NO_HOLD, "--lazy"]]:
            with self.subTest(search=search):
                result = self.export(search)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("--export wrote nothing", result.stderr)
                self.assertEqual(tree(self.top), before)
                # Without --export the same search reports its result and succeeds.
                self.assertEqual(endings(search, self.root).returncode, 0)

    def seed_both_sides(self):
        self.assertEqual(self.export(TINY).returncode, 0)
        self.assertEqual(self.export(TINY_BLACK).returncode, 0)
        files = tree(self.top)
        self.assertIn("package/Certs/Case/White.lean", files)
        self.assertIn("package/Certs/Case/Black.lean", files)
        return files

    def test_start_outside_the_family_fails_and_keeps_both_sides(self):
        before = self.seed_both_sides()
        result = self.export(OUTSIDE)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("outside this family, so --export wrote nothing", result.stderr)
        self.assertEqual(tree(self.top), before)

    def test_side_with_only_a_king_loses_its_earlier_export(self):
        self.seed_both_sides()
        result = self.export(QUEEN)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("removed an earlier export for Black", result.stdout)
        after = tree(self.root)
        self.assertEqual([name for name in after if "Black" in name], [])
        self.assertIn(b"From 8/8/8/5k2/8/8/1Q6/K7 w", after["Certs/Case/White/Data.lean"])

    def test_spellings_of_one_folder_give_one_module(self):
        self.assertEqual(self.export(TINY).returncode, 0)
        plain = tree(self.root)
        self.assertIn(b"namespace Certs.Case.White\n", plain["Certs/Case/White/Data.lean"])
        for folder in ["./Certs/Case", "Certs/Case/", "Certs//Case", "Certs\\Case", ".\\Certs\\Case\\"]:
            with self.subTest(folder=folder), tempfile.TemporaryDirectory() as other:
                self.assertEqual(endings([*TINY, "--export", folder], other).returncode, 0)
                self.assertEqual(tree(other), plain)

    def test_folder_that_names_no_module_is_refused(self):
        inside = str(self.top / "Absolute")
        for folder in ["../Out", "Certs/../../Out", inside, "Certs/9lives", "Certs/two words", "Certs/a-b", ""]:
            with self.subTest(folder=folder):
                before = tree(self.top)
                self.assertNotEqual(self.export(TINY, folder).returncode, 0)
                self.assertEqual(tree(self.top), before)

    def test_export_with_a_leading_dot_builds(self):
        folder = ROOT / "Certs" / "ExportSmoke"
        self.assertFalse(folder.exists(), f"remove {folder} first")
        try:
            result = endings([*TINY, "--export", "./Certs/ExportSmoke"], ROOT)
            self.assertEqual(result.returncode, 0, result.stderr)
            build = subprocess.run(
                ["lake", "build", "Certs.ExportSmoke.White", "--wfail"],
                cwd=ROOT, capture_output=True, text=True, encoding="utf-8", errors="replace",
            )
            self.assertEqual(build.returncode, 0, build.stdout + build.stderr)
        finally:
            shutil.rmtree(folder, ignore_errors=True)


class Arguments(unittest.TestCase):
    def test_from_without_a_start_says_what_is_missing(self):
        with tempfile.TemporaryDirectory() as scratch:
            for args, words in [(["--from"], "--from needs a placement and a turn"),
                                (["Q", "--from", "8/8/8/5k2/8/8/1Q6/K7 w"], "--from comes first")]:
                with self.subTest(args=args):
                    result = endings(args, scratch)
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn(words, result.stderr)


if __name__ == "__main__":
    unittest.main()

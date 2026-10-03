#!/usr/bin/env python3
"""Execute the real scanner on fixtures: every root audit must actually be read.
This reproduces the v36 joined-Path regression without editing old receipts.
"""
from pathlib import Path
import shutil, subprocess, sys, tempfile, unittest
ROOT = Path(__file__).resolve().parents[1]
SOURCES = ["Mukanov.lean", "Main.lean", "AxiomAudit.lean"] + [
    f"AxiomAuditV{v}.lean" for v in range(30, 37)] + ["Mukanov/Nested/Example.lean"]

class ProofEscapeScanGuards(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        (self.root / "scripts").mkdir()
        for name in ["check_proof_escapes.py", "audit_common.py"]:
            shutil.copy2(ROOT / "scripts" / name, self.root / "scripts" / name)
        for name in SOURCES:
            p = self.root / name
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text("theorem fixture_true : True := by trivial\n")
    def run_scanner(self):
        return subprocess.run([sys.executable, "scripts/check_proof_escapes.py"],
            cwd=self.root, capture_output=True, text=True, timeout=10)
    def test_valid_fixture_passes_every_path(self):
        r = self.run_scanner()
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
        self.assertIn(f"{len(SOURCES)} Lean source files", r.stdout)
    def test_comments_and_strings_are_not_executable_escapes(self):
        (self.root / "Main.lean").write_text(
            '/- sorry /- axiom -/ native_decide -/\ndef note : String := "sorry admit axiom"\n')
        r = self.run_scanner()
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
    def test_old_joined_path_regression_fails_clean_fixture(self):
        p = self.root / "scripts/check_proof_escapes.py"
        old = p.read_text()
        good = 'Path("AxiomAuditV35.lean"), Path("AxiomAuditV36.lean")'
        self.assertIn(good, old)
        p.write_text(old.replace(good, 'Path("AxiomAuditV35.lean", "AxiomAuditV36.lean")'))
        r = self.run_scanner()
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("NotADirectoryError", r.stderr)

for index, name in enumerate(SOURCES):
    def test_escape(self, name=name):
        (self.root / name).write_text("theorem fixture_bad : True := by sorry\n")
        r = self.run_scanner()
        self.assertNotEqual(r.returncode, 0)
        self.assertIn(name + ":", r.stdout + r.stderr)
        self.assertIn("Forbidden proof escape", r.stdout + r.stderr)
    setattr(ProofEscapeScanGuards, f"test_reject_escape_in_source_{index:02d}", test_escape)
    if name != "Mukanov/Nested/Example.lean":
        def test_missing(self, name=name):
            (self.root / name).unlink()
            r = self.run_scanner()
            self.assertNotEqual(r.returncode, 0)
        setattr(ProofEscapeScanGuards, f"test_reject_missing_root_{index:02d}", test_missing)

for token in ["sorry", "admit", "axiom", "native_decide", "sorryAx"]:
    def test_token(self, token=token):
        (self.root / "Main.lean").write_text(token + " fixture\n")
        r = self.run_scanner()
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("Forbidden proof escape", r.stdout + r.stderr)
    setattr(ProofEscapeScanGuards, "test_reject_token_" + token, test_token)

if __name__ == "__main__":
    unittest.main()

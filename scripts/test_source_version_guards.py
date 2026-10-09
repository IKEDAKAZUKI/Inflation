#!/usr/bin/env python3
"""Regression tests for the source-version gate in the manuscript audit."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
FIXTURE_FILES = (
    "scripts/check_coverage.py", "scripts/check_source_versions.py", "COVERAGE.md",
    "paper/manuscript/main.tex", "paper/manuscript/references.bib",
    "paper/MANUSCRIPT_SHA256", "paper/REFERENCES_SHA256", "paper/SOURCE_VERSIONS.json",
    "paper/versions/drive-20260910-manuscript.tex",
)

class SourceVersionGateTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="inflation-source-guard-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        for name in FIXTURE_FILES:
            destination = self.root / name
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / name, destination)

    def run_gate(self):
        return subprocess.run(
            [sys.executable, "scripts/check_coverage.py"], cwd=self.root,
            capture_output=True, text=True, timeout=30, check=False,
        )

    def test_complete_source_versions_are_checked(self):
        result = self.run_gate()
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("Source versions OK:", result.stdout)

    def test_missing_version_registry_rejects_coverage_gate(self):
        (self.root / "paper/SOURCE_VERSIONS.json").unlink()
        result = self.run_gate()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("coverage registry OK:", result.stdout)
        self.assertIn("SOURCE_VERSIONS.json", result.stderr)

    def test_changed_requested_manuscript_rejects_coverage_gate(self):
        path = self.root / "paper/versions/drive-20260910-manuscript.tex"
        path.write_bytes(path.read_bytes() + b"\n% guard-test alteration\n")
        result = self.run_gate()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("coverage registry OK:", result.stdout)
        self.assertIn("Source hash mismatch: requested_drive", result.stderr)

if __name__ == "__main__":
    unittest.main()

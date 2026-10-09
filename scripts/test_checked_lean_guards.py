#!/usr/bin/env python3
"""Executable runner regression tests using a controlled compiler stand-in.
These tests check orchestration, not Lean theorem correctness.
"""
from pathlib import Path
import json
import os
import subprocess
import sys
import tempfile
import unittest

RUNNER = Path(__file__).with_name('checked_lean.py').resolve()

class CheckedLeanGuards(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix='inflation-runner-guard-')
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.source = self.root / 'Case.lean'
        self.source.write_text('source\n')
        self.target = self.root / 'Case.olean'
        self.target.write_bytes(b'previous verified output')
        self.compiler = self.root / 'compiler'
        self.compiler.write_text('#!' + sys.executable + '\n' + '''
import os, pathlib, sys, time
mode = os.environ.get('RUNNER_GUARD_MODE', 'success')
if mode == 'timeout': time.sleep(5)
if mode == 'mutate': pathlib.Path(sys.argv[-1]).write_text('changed source')
if '-o' in sys.argv and mode != 'missing':
    p = pathlib.Path(sys.argv[sys.argv.index('-o') + 1])
    p.write_bytes(b'' if mode == 'empty' else b'fresh proof object')
if mode == 'failure': raise SystemExit(23)
''')
        self.compiler.chmod(0o700)

    def invoke(self, mode='success', export=True, timeout=5, lean=None):
        args = [sys.executable, str(RUNNER), '--root', str(self.root),
                '--lean', str(lean or self.compiler), '--source', 'Case.lean',
                '--log', str(self.root / 'check.log'), '--receipt', str(self.root / 'check.json'),
                '--timeout', str(timeout)]
        if export:
            args += ['--output', str(self.target)]
        env = dict(os.environ, RUNNER_GUARD_MODE=mode)
        proc = subprocess.run(args, capture_output=True, text=True, env=env, timeout=15)
        record_path = self.root / 'check.json'
        record = json.loads(record_path.read_text()) if record_path.exists() else None
        return proc, record

    def assert_failure_retains(self, mode, expected, timeout=5):
        proc, record = self.invoke(mode, timeout=timeout)
        self.assertEqual(proc.returncode, expected, proc.stderr)
        self.assertEqual(record['exit_code'], expected)
        self.assertFalse(record['passed'])
        self.assertFalse(record['output_verified_this_invocation'])
        self.assertFalse(record['output_committed'])
        self.assertEqual(self.target.read_bytes(), b'previous verified output')
        self.assertEqual(list(self.root.glob('.Case-*.olean')), [])

    def test_success_atomically_replaces_output(self):
        proc, record = self.invoke()
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertTrue(record['passed'])
        self.assertTrue(record['output_committed'])
        self.assertEqual(self.target.read_bytes(), b'fresh proof object')
        self.assertNotEqual(record['previous_output_sha256'], record['output_sha256_after'])

    def test_nonzero_exit_is_propagated_and_partial_output_rejected(self):
        self.assert_failure_retains('failure', 23)

    def test_timeout_is_propagated_and_stale_output_not_certified(self):
        self.assert_failure_retains('timeout', 124, timeout=0.2)

    def test_success_without_output_fails_closed(self):
        self.assert_failure_retains('missing', 125)

    def test_empty_output_fails_closed(self):
        self.assert_failure_retains('empty', 125)

    def test_source_mutation_fails_closed(self):
        self.assert_failure_retains('mutate', 125)

    def test_non_export_success_records_no_export(self):
        proc, record = self.invoke(export=False)
        self.assertEqual(proc.returncode, 0)
        self.assertIsNone(record['output'])
        self.assertFalse(record['output_committed'])
        self.assertEqual(self.target.read_bytes(), b'previous verified output')

    def test_non_export_failure_propagates(self):
        proc, record = self.invoke('failure', export=False)
        self.assertEqual(proc.returncode, 23)
        self.assertEqual(record['child_exit_code'], 23)

    def test_missing_executable_is_recorded(self):
        proc, record = self.invoke(lean=self.root / 'absent')
        self.assertEqual(proc.returncode, 125)
        self.assertIn('FileNotFoundError', record['failure'])

    def test_prior_receipt_is_immutable(self):
        proc, _ = self.invoke()
        self.assertEqual(proc.returncode, 0)
        old = (self.root / 'check.json').read_bytes()
        proc, _ = self.invoke()
        self.assertNotEqual(proc.returncode, 0)
        self.assertEqual((self.root / 'check.json').read_bytes(), old)

    def test_bad_timeout_is_rejected(self):
        proc, record = self.invoke(timeout=0)
        self.assertNotEqual(proc.returncode, 0)
        self.assertIsNone(record)

    def test_source_output_collision_is_rejected(self):
        self.target = self.source
        proc, record = self.invoke()
        self.assertNotEqual(proc.returncode, 0)
        self.assertIsNone(record)
        self.assertEqual(self.source.read_text(), 'source\n')

if __name__ == '__main__':
    unittest.main()

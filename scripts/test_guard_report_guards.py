#!/usr/bin/env python3
"""Fail-closed accounting adapters retain every historical guard execution."""
import unittest
from guard_report import reported_count

class GuardReportGuards(unittest.TestCase):
    def test_unittest_summary(self):
        self.assertEqual(reported_count('test_example_guards.py', 'Ran 11 tests in 0.041s\n\nOK\n'), (11, 'unittest_summary'))
    def test_single_test(self):
        self.assertEqual(reported_count('test_example_guards.py', 'Ran 1 test in 0.001s\n\nOK\n')[0], 1)
    def test_four_preserved_formats_recover_130(self):
        cases = [
            ('test_v30_audit_guards.py','v30 additive audit guards OK: 23 tests\n',23),
            ('test_v30_contract_guards.py','v30 scope/preservation guard tests OK: 21\n',21),
            ('test_v31_audit_guards.py','v31 three-generation audit guards OK: 50 tests\n',50),
            ('test_v31_contract_guards.py','v31 scope/preservation guard tests OK: 36\n',36),
        ]
        self.assertEqual(sum(reported_count(p,t)[0] for p,t,n in cases),130)
        for p,t,n in cases:
            self.assertEqual(reported_count(p,t),(n,'preserved_legacy_format'))
    def test_unknown_is_not_zero(self):
        with self.assertRaises(ValueError): reported_count('test_example_guards.py','done\n')
    def test_duplicate_summary_rejected(self):
        with self.assertRaises(ValueError): reported_count('test_example_guards.py','Ran 1 test in 0.1s\nRan 1 test in 0.2s\n')
    def test_wrong_legacy_identity_rejected(self):
        with self.assertRaises(ValueError): reported_count('test_v31_contract_guards.py','v30 scope/preservation guard tests OK: 21\n')
    def test_legacy_in_generic_suite_rejected(self):
        with self.assertRaises(ValueError): reported_count('test_example_guards.py','v30 scope/preservation guard tests OK: 21\n')
    def test_zero_count_rejected(self):
        with self.assertRaises(ValueError): reported_count('test_example_guards.py','Ran 0 tests in 0.1s\n')
    def test_mixed_summaries_rejected(self):
        with self.assertRaises(ValueError): reported_count('test_v30_audit_guards.py','v30 additive audit guards OK: 23 tests\nRan 23 tests in 0.1s\n')

if __name__ == '__main__':
    unittest.main()

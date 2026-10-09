#!/usr/bin/env python3
"""Guard the additive runner preparation without deleting any local files."""
from pathlib import Path
import os
import tempfile
import unittest
from unittest.mock import patch
import ci_runner_disk as disk
from ci_workflow_equivalence import check,render,ORIGINAL_WORKFLOW_SHA

ROOT=Path(__file__).resolve().parents[1]

class DiskSafety(unittest.TestCase):
    def test_dry_run_never_executes(self):
        with patch.object(disk.subprocess,'run') as run:
            result=disk.prepare(28,False)
            run.assert_not_called()
            self.assertFalse(result['performed'])
            self.assertFalse(result['source_or_dependency_deletion'])
    def test_developer_host_rejected(self):
        with patch.object(disk.platform,'system',return_value='Darwin'), patch.dict(os.environ,{},clear=True), patch.object(disk.subprocess,'run') as run:
            with self.assertRaises(RuntimeError):disk.prepare(28,True)
            run.assert_not_called()
    def test_non_github_linux_rejected(self):
        with self.assertRaises(RuntimeError):disk.validate_host({},'Linux')
    def test_self_hosted_runner_rejected(self):
        with self.assertRaises(RuntimeError):
            disk.validate_host({'GITHUB_ACTIONS':'true','RUNNER_ENVIRONMENT':'self-hosted','RUNNER_OS':'Linux'},'Linux')
    def test_unexpected_workspace_rejected(self):
        with self.assertRaises(RuntimeError):
            disk.validate_host({'GITHUB_ACTIONS':'true','RUNNER_ENVIRONMENT':'github-hosted','RUNNER_OS':'Linux','GITHUB_WORKSPACE':'/tmp'},'Linux')
    def test_invalid_space_floor(self):
        for amount in [0,-1,101]:
            with self.assertRaises(ValueError):disk.prepare(amount,False)
    def test_protected_paths_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            workspace=Path(tmp)/'source';workspace.mkdir()
            for target in [str(workspace),str(workspace.parent),str(workspace/'.lake'),'/', '/tmp/.elan']:
                with patch.object(disk,'UNUSED_HOSTED_TOOLS',(target,)):
                    with self.assertRaises(RuntimeError):disk.validate_targets(workspace)
    def test_only_fixed_unused_tooling(self):
        self.assertEqual(disk.UNUSED_HOSTED_TOOLS,('/usr/local/lib/android','/usr/share/dotnet','/opt/ghc','/opt/hostedtoolcache/CodeQL','/usr/share/swift'))
    def test_original_workflow_preserved(self):
        result=check(ROOT)
        self.assertTrue(result['original_workflow_byte_preserved'])
        self.assertTrue(result['original_checks_preserved'])
    def test_modified_original_rejected(self):
        original=(ROOT/'.github/workflows/lean.yml').read_text()
        with self.assertRaises(ValueError):render(original.replace('lake env lean','echo lean'))
    def test_opt_in_event_only(self):
        text=(ROOT/'.github/workflows/lean-disk-safe.yml').read_text()
        self.assertIn('types: [labeled]',text)
        self.assertIn("github.event.label.name == 'lean-disk-safe'",text)
        self.assertNotIn('pull_request_target',text)
        self.assertNotIn('workflow_dispatch:',text)
        self.assertNotIn('types: [ready_for_review]',text)
        self.assertLess(text.index('Prepare disposable runner disk'),text.index('uses: leanprover/lean-action'))
    def test_missing_original_check_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);folder=root/'.github/workflows';folder.mkdir(parents=True)
            original=(ROOT/'.github/workflows/lean.yml').read_text()
            (folder/'lean.yml').write_text(original)
            bad=render(original).replace('          python3 scripts/check_axioms.py axiom-audit.log\n','')
            (folder/'lean-disk-safe.yml').write_text(bad)
            with self.assertRaises(ValueError):check(root)

if __name__=='__main__':unittest.main()

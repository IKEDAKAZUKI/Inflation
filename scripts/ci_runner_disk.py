#!/usr/bin/env python3
"""Prepare only a disposable GitHub-hosted Ubuntu runner, never a developer host.
The repository, Lean toolchain, mathlib and all proof artifacts are excluded.
No cleanup is performed without --execute and all environment checks passing.
"""
from __future__ import annotations
import argparse
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
from typing import Mapping

# Fixed preinstalled tools unused by this Lean-only workflow. These are not
# project caches, dependency sources, credentials, or user-owned directories.
UNUSED_HOSTED_TOOLS=(
    '/usr/local/lib/android',
    '/usr/share/dotnet',
    '/opt/ghc',
    '/opt/hostedtoolcache/CodeQL',
    '/usr/share/swift',
)
GIB=1024**3

def validate_host(env: Mapping[str,str], system: str) -> Path:
    if system!='Linux' or env.get('GITHUB_ACTIONS')!='true':
        raise RuntimeError('Cleanup is restricted to GitHub-hosted Linux jobs')
    if env.get('RUNNER_ENVIRONMENT')!='github-hosted' or env.get('RUNNER_OS')!='Linux':
        raise RuntimeError('A disposable GitHub-hosted runner is required')
    workspace=Path(env.get('GITHUB_WORKSPACE','')).absolute()
    if not str(workspace).startswith('/home/runner/work/') or not workspace.is_dir():
        raise RuntimeError('Unexpected hosted-runner workspace')
    if env.get('GITHUB_REPOSITORY')!='IKEDAKAZUKI/Inflation':
        raise RuntimeError('Unexpected repository')
    if not (workspace/'lean-toolchain').is_file():
        raise RuntimeError('The original checked-out Lean project is missing')
    return workspace

def validate_targets(workspace: Path) -> None:
    workspace=workspace.resolve()
    for name in UNUSED_HOSTED_TOOLS:
        target=Path(name)
        if not target.is_absolute() or target==Path('/'):
            raise RuntimeError('Unsafe cleanup path: '+name)
        if target.is_symlink():
            continue
        resolved=target.resolve()
        if resolved in workspace.parents or resolved==workspace or workspace in resolved.parents:
            raise RuntimeError('The project cannot be a cleanup target')
        if any(part in {'.lake','.elan','.git','.ssh'} for part in target.parts):
            raise RuntimeError('Protected build or authentication path')

def prepare(min_free_gib: float, execute: bool) -> dict:
    if not 0<min_free_gib<=100:
        raise ValueError('The requested disk floor must be between 0 and 100 GiB')
    report={'schema_version':1,'execute_requested':execute,
            'cleanup_scope':'unused_preinstalled_tools_on_disposable_GitHub_host',
            'targets':list(UNUSED_HOSTED_TOOLS),'required_free_bytes':int(min_free_gib*GIB),
            'source_or_dependency_deletion':False,'performed':False}
    if not execute:
        return report
    workspace=validate_host(os.environ,platform.system())
    validate_targets(workspace)
    before=shutil.disk_usage(workspace)
    report['free_bytes_before']=before.free
    report['removed']=[]
    report['skipped_symlinks']=[]
    for name in UNUSED_HOSTED_TOOLS:
        if Path(name).is_symlink():
            report['skipped_symlinks'].append(name)
            continue
        if Path(name).exists():
            subprocess.run(['sudo','rm','-rf','--',name],check=True,timeout=180)
            report['removed'].append(name)
    after=shutil.disk_usage(workspace)
    report.update({'free_bytes_after':after.free,'performed':True,
                   'disk_floor_met':after.free>=report['required_free_bytes']})
    output=Path(os.environ['RUNNER_TEMP'])/'lean-disk-preparation.json'
    output.write_text(json.dumps(report,indent=2)+'\n')
    if not report['disk_floor_met']:
        raise RuntimeError('Insufficient free disk for the complete proof build: '+json.dumps(report))
    return report

def main() -> None:
    ap=argparse.ArgumentParser()
    ap.add_argument('--execute',action='store_true')
    ap.add_argument('--min-free-gib',type=float,default=28)
    args=ap.parse_args()
    print(json.dumps(prepare(args.min_free_gib,args.execute),indent=2))

if __name__=='__main__':
    main()

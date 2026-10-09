#!/usr/bin/env python3
"""Fresh v32 modules + fixed new-target kernel audit, explicitly NOT a full build.

Default: first build the exact independent-spec dependency closure with Lake.
--reuse-built-dependencies: use already compiled, pinned dependencies; every
NEW module and its independent specification is still freshly compiled. This
mode is recorded, not conflated with a new full-library build or hosted CI.
The standard full verification remains scripts/verify_release.py.
"""
from __future__ import annotations
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time
from verify_release import source_inventory
from check_v32_contracts import MODULES, check
from check_axioms import ALLOWED, validate, validate_source
from v32_audit import normalize_v32, validate_sources


def ordered_modules(root: Path) -> list[str]:
    modules = {p[:-5].replace('/', '.'): p for p in MODULES}
    ordered: list[str] = []
    visiting: set[str] = set()
    def visit(m: str) -> None:
        if m in ordered:
            return
        if m in visiting:
            raise ValueError('New-module import cycle: ' + m)
        visiting.add(m)
        for line in (root/modules[m]).read_text().splitlines():
            if line.startswith('import '):
                for dep in line.split()[1:]:
                    if dep in modules:
                        visit(dep)
        visiting.remove(m)
        ordered.append(m)
    for m in sorted(modules):
        visit(m)
    return ordered


def verify_dependencies(root: Path) -> list[dict]:
    expected = json.loads((root/'lake-manifest.json').read_text())['packages']
    result = []
    for entry in expected:
        p = root/'.lake/packages'/entry['name']
        head = subprocess.check_output(['git', '-C', str(p), 'rev-parse', 'HEAD'], text=True).strip()
        if head != entry['rev']:
            raise ValueError('Dependency revision mismatch: ' + entry['name'])
        subprocess.run(['git', '-C', str(p), 'diff', '--quiet', 'HEAD', '--'], check=True)
        result.append({'name':entry['name'], 'revision':head, 'tracked_files_clean':True})
    return result


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--output', type=Path, default=Path('verification/review-v32-local'))
    ap.add_argument('--reuse-built-dependencies', action='store_true')
    ap.add_argument('--lake', default='lake')
    ap.add_argument('--lean', help='Explicit Lean executable with an already configured LEAN_PATH; default lake env lean.')
    args = ap.parse_args()
    root = Path.cwd()
    out = args.output.resolve()
    for name in ('review-v29-release', 'review-v30-local', 'review-v31-local'):
        protected = (root/'verification'/name).resolve()
        if out == protected or protected in out.parents:
            ap.error('Refusing to overwrite a frozen historical receipt')
    if (out/'RESULT.json').exists():
        ap.error('Use a fresh output directory; an existing receipt will not be overwritten')
    out.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_NUM_THREADS='1')
    before = source_inventory()
    checks: list[dict] = []
    failure: str | None = None
    deps: list[dict] = []
    checked_new = 0
    started = datetime.datetime.now(datetime.timezone.utc).isoformat()
    def run(name: str, command: list[str], timeout: int = 1200) -> None:
        print('START', name, flush=True)
        t = time.monotonic()
        path = out/(name+'.log')
        with path.open('w') as f:
            proc = subprocess.run(command, stdout=f, stderr=subprocess.STDOUT,
                                  cwd=root, env=env, timeout=timeout)
        record = {'name':name,'command':command,'exit_code':proc.returncode,
                  'elapsed_seconds':round(time.monotonic()-t,3),
                  'log':path.name,'log_sha256':hashlib.sha256(path.read_bytes()).hexdigest()}
        checks.append(record)
        print('DONE', name, proc.returncode, flush=True)
        if proc.returncode:
            raise RuntimeError(name+' failed; see '+str(path))
    try:
        check(root)
        deps = verify_dependencies(root)
        for name in ('check_imports','check_proof_escapes','test_audit_guards','test_claim_guards',
                     'test_source_version_guards','check_source_versions','check_coverage','check_claims',
                     'check_v30_contracts','check_v31_contracts','check_v32_contracts','prepare_release_audit'):
            run(name, ['python3', 'scripts/'+name+'.py'])
        if not args.reuse_built_dependencies:
            run('target_dependency_build', [args.lake,'build','+Mukanov.Paper.ReviewV32Spec'],2400)
        prefix = [args.lean] if args.lean else [args.lake,'env','lean']
        for module in ordered_modules(root):
            name = module.replace('.','/')
            target = root/'.lake/build/lib/lean'/(name+'.olean')
            target.parent.mkdir(parents=True, exist_ok=True)
            run('fresh_'+module.split('.')[-1], prefix+[name+'.lean','-o',str(target)],600)
        old, v30, v31, new = validate_sources(root)
        audit = (root/'AxiomAuditV32.lean').read_text().replace(
            'import Mukanov\n','import Mukanov.Paper.ReviewV32Spec\n',1)
        validate_source(normalize_v32(audit),new)
        audit_path = out/'NewTargetAudit.lean'
        audit_path.write_text(audit)
        run('new_target_kernel_audit', prefix+[str(audit_path)],600)
        checked_new = validate(normalize_v32((out/'new_target_kernel_audit.log').read_text()),new)
        print(f'NEW-target kernel audit OK: {checked_new}/{len(new)}', flush=True)
    except Exception as exc:
        failure = repr(exc)
        print(failure, flush=True)
    after = source_inventory()
    if before != after:
        failure = (failure or '')+' SOURCE INPUTS CHANGED DURING VERIFICATION'
    compiler = [args.lean,'--version'] if args.lean else [args.lake,'env','lean','--version']
    version = subprocess.check_output(compiler,env=env,text=True).strip()
    receipt = {'started_at_utc':started,
        'finished_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'base_commit':subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip(),
        'lean_version':version,'lean_toolchain':(root/'lean-toolchain').read_text().strip(),
        'dependency_revisions':deps,'dependencies_reused':args.reuse_built_dependencies,
        'verification_scope':'All static guards, all 7 NEW modules freshly compiled in import order, '
            'including 7 independent propositions, and 102 fixed NEW declarations kernel-audited. '
            'NOT a fresh full library build, all-2282-target local audit, or new-head hosted CI.',
        'source_inputs':before,'source_unchanged':before==after,'checks':checks,
        'new_kernel_targets':checked_new,'old_fixed_targets_retained':2180,
        'total_fixed_targets_required_by_integrated_ci':2282,
        'allowed_axioms':sorted(ALLOWED),'full_paper_complete':False,
        'remote_push_performed_at_local_verification':False,
        'hosted_new_head_integration_at_local_verification':False,
        'auxiliary_actions_before_local_verification':[{'run_id':36510018213,'attempt':1,'purpose':'exact-cache-only transport','conclusion':'failure','rerun_requested':False}],
        'passed':failure is None,'failure':failure}
    (out/'RESULT.json').write_text(json.dumps(receipt,indent=2)+'\n')
    raise SystemExit(0 if failure is None else 1)

if __name__ == '__main__':
    main()

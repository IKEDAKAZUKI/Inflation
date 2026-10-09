#!/usr/bin/env python3
"""Resume exact-source v42 verification after a real runner-guard timeout.
The failed r2 and r3 receipts are immutable. Its 22 successful fresh compiler receipts
are rechecked and explicitly reused; NONE is described as re-executed here. The complete failed r3 continuation is also fingerprinted.
Every static check, the full build, ALL 47 unchanged guard suites and the
complete 3896-target audit are executed again. No GitHub writes occur here.
"""
from __future__ import annotations
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'scripts'))
from checked_lean import stop_group
from verify_v42_local import source_inventory, COUNTS
from verify_v36_local import dependencies
from v42_guard_suites import suite_args

PRIOR = ROOT / 'verification/review-v42-final-local-r2/RESULT.json'
OUT = ROOT / 'verification/review-v42-final-local-r4'
PRIOR_HASH = '266cd8b96ad168a04babad319c0946b85040569fc9fa51d3cd1b587b64e31f76'

def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main() -> int:
    os.chdir(ROOT)
    if OUT.exists():
        raise ValueError('The continuation output already exists. Preserve and inspect it.')
    assert sha(PRIOR) == PRIOR_HASH
    prior = json.loads(PRIOR.read_text())
    assert prior['passed'] is False and prior['source_unchanged']
    assert prior['fresh_new_modules'] == 22 and prior['full_build_performed']
    assert len(prior['checks']) == 30
    assert prior['checks'][-1]['name'] == 'all_guard_suites'
    assert prior['checks'][-1]['exit_code'] != 0
    assert all(r['exit_code'] == 0 and not r['timed_out'] for r in prior['checks'][:29])
    before = source_inventory()
    dep_before = dependencies(ROOT)
    assert before == prior['source_inputs'], 'No changed source may inherit compilation evidence.'
    assert dep_before == prior['dependencies_before'] == prior['dependencies_after']
    base = subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip()
    assert base == prior['base_commit']
    intermediate = ROOT/'verification/review-v42-final-local-r3/RESULT.json'
    intermediate_hash = 'a6f399a7ad368aa6fc888aafc684e94f913ba9432f1df68325af2ab461c456cb'
    assert sha(intermediate) == intermediate_hash
    previous_continuation = json.loads(intermediate.read_text())
    assert previous_continuation['passed'] is False
    assert previous_continuation['source_unchanged'] and previous_continuation['source_inputs'] == before
    assert previous_continuation['dependencies_before'] == previous_continuation['dependencies_after'] == dep_before
    assert previous_continuation['guard_summary'] == {'suites':47, 'executions':2019, 'passed':True}
    assert len(previous_continuation['checks']) == 31
    assert all(r['exit_code'] == 0 and not r['timed_out'] for r in previous_continuation['checks'][:30])
    assert previous_continuation['checks'][-1]['name'] == 'prepare_audit'
    assert previous_continuation['checks'][-1]['exit_code'] != 0
    for r in previous_continuation['checks']:
        assert sha(intermediate.parent/r['log']) == r['log_sha256']
    modules = json.loads((ROOT / 'paper/REVIEW_V42_MODULES.json').read_text())
    assert len(modules) == len(set(modules)) == 22
    records = []
    reused_evidence = []
    for source, record in zip(modules, prior['checks'][:22], strict=True):
        assert record['name'] == 'fresh_' + Path(source).stem
        log = PRIOR.parent / record['log']
        assert sha(log) == record['log_sha256']
        args = record['command']
        receipt = Path(args[args.index('--receipt') + 1]).resolve()
        receipt.relative_to(PRIOR.parent)
        cr = json.loads(receipt.read_text())
        assert cr['passed'] and cr['child_exit_code'] == cr['exit_code'] == 0
        assert not cr['timed_out'] and cr['output_committed'] and cr['output_verified_this_invocation']
        assert Path(cr['source']).resolve() == ROOT / source
        assert cr['source_sha256_before'] == cr['source_sha256_after'] == before[source]
        compiler_log = Path(cr['log']).resolve()
        compiler_log.relative_to(PRIOR.parent)
        assert sha(compiler_log) == cr['log_sha256']
        records.append({**record, 'log': '../review-v42-final-local-r2/' + record['log'],
            'executed_in_this_invocation': False,
            'evidence_reused_from': str(PRIOR.relative_to(ROOT))})
        reused_evidence.append({'source': source,
            'receipt': str(receipt.relative_to(ROOT)), 'receipt_sha256': sha(receipt),
            'compiler_log': str(compiler_log.relative_to(ROOT)),
            'compiler_log_sha256': sha(compiler_log),
            'fresh_compilation_finished_at_utc': cr['finished_at_utc']})
    OUT.mkdir()
    env = os.environ.copy()
    env['LEAN_PATH'] = subprocess.check_output(['lake','env','printenv','LEAN_PATH'], text=True).strip()
    lean = subprocess.check_output(['lake','env','which','lean'], text=True).strip()
    version = subprocess.check_output([lean, '--version'], env=env, text=True).strip()
    assert version == prior['lean_version']
    tasks = []
    for name in ['check_imports','check_v42_proof_escapes','check_source_versions',
                 'check_coverage','check_claims','check_v42_contracts']:
        tasks.append((name, [sys.executable, 'scripts/' + name + '.py'], 300))
    tasks.extend([
        ('full_build', ['lake','build'], 1800),
        ('all_guard_suites', [sys.executable, 'scripts/guard_report.py', '--root', str(ROOT),
            '--output', str(OUT/'guards'), *suite_args(ROOT)], 1200),
        ('prepare_audit', [sys.executable, 'scripts/prepare_release_audit.py'], 1200),
        ('all_target_lean_audit', [lean, 'GeneratedReleaseAudit.lean'], 900),
        ('all_target_validator', [sys.executable, 'scripts/check_axioms.py',
            str(OUT/'all_target_lean_audit.log')], 300)])
    failed = False
    for name, command, timeout in tasks:
        print('START', name, flush=True)
        started = time.monotonic()
        log = OUT / (name + '.log')
        code, timed, error = 125, False, None
        with log.open('xb') as stream:
            try:
                proc = subprocess.Popen(command, cwd=ROOT, env=env, stdout=stream,
                    stderr=subprocess.STDOUT, start_new_session=True)
                try:
                    rc = proc.wait(timeout=timeout)
                    code = rc if rc >= 0 else 128-rc
                except subprocess.TimeoutExpired:
                    stop_group(proc)
                    code, timed = 124, True
            except OSError as exc:
                error = str(exc)
                stream.write((error+'\n').encode())
        record = {'name': name, 'command': command, 'exit_code': code, 'timed_out': timed,
            'elapsed_seconds': round(time.monotonic()-started, 3), 'log': log.name,
            'log_sha256': sha(log), 'launch_error': error, 'executed_in_this_invocation': True}
        records.append(record)
        print('END', json.dumps(record), flush=True)
        if code:
            print(log.read_text()[-16000:], flush=True)
            failed = True
            break
    after = source_inventory()
    try:
        dep_after = dependencies(ROOT)
    except Exception as exc:
        dep_after = {'error': str(exc)}
        failed = True
    if before != after or dep_before != dep_after or sha(PRIOR) != PRIOR_HASH or sha(intermediate) != intermediate_hash:
        failed = True
    gp = OUT/'guards/SUMMARY.json'
    guards = json.loads(gp.read_text()) if gp.exists() else None
    success = not failed and len(records) == 33
    result = {
        'schema_version': 2, 'evidence_kind': 'exact-source-continuation-after-guard-timeout',
        'verified_at_utc': dt.datetime.now(dt.timezone.utc).isoformat(),
        'base_commit': base, 'lean_toolchain': (ROOT/'lean-toolchain').read_text().strip(),
        'lean_version': version, 'dependencies_before': dep_before, 'dependencies_after': dep_after,
        'source_inputs': before, 'source_unchanged': before == after,
        'source_inventory_sha256': hashlib.sha256(json.dumps(before,sort_keys=True,separators=(',',':')).encode()).hexdigest(),
        'checks': records, 'passed': success, 'exit_code': 0 if success else 1,
        'expected_stages': 33, 'new_modules': 22, 'fresh_new_modules': 22,
        'fresh_new_modules_this_invocation': 0, 'successful_compilation_stages_reused': 22,
        'verification_stages_reexecuted': len(records)-22,
        'prior_receipt': str(PRIOR.relative_to(ROOT)), 'prior_receipt_sha256': PRIOR_HASH,
        'prior_receipt_passed': False, 'prior_failed_stage': 'all_guard_suites',
        'intermediate_failed_receipt':str(intermediate.relative_to(ROOT)),
        'intermediate_failed_receipt_sha256':intermediate_hash,
        'intermediate_failed_stage':'prepare_audit',
        'intermediate_guard_summary':previous_continuation['guard_summary'],
        'sleep_prevention':'caffeinate -i -s for this verification command only; no test timeout changed',
        'reused_fresh_compilation_evidence': reused_evidence,
        'continuation_script': str(Path(__file__).resolve().relative_to(ROOT)),
        'continuation_script_sha256': sha(Path(__file__).resolve()),
        'unchanged_guard_suites_and_timeouts': True,
        'guard_summary': ({'suites': guards['completed_suites'], 'executions': guards['total_executions'],
            'passed': guards['passed']} if guards else None),
        'full_build_performed': any(c['name']=='full_build' and c['exit_code']==0 and
            c['executed_in_this_invocation'] for c in records),
        'audit_counts': COUNTS, 'audit_targets_are_selected_milestones': True,
        'full_paper_complete': False, 'publication_performed_at_verification_time': False,
        'hosted_ci_requested_at_verification_time': False,
        'scope': prior['scope'], 'axiom_audit_is_independent_alternative_kernel_replay': False}
    path = OUT/'RESULT.json'
    path.write_text(json.dumps(result,indent=2)+'\n')
    print('V42_CONTINUATION_RESULT', json.dumps({'passed': success, 'receipt':str(path),
        'receipt_sha256':sha(path), 'guard_summary':result['guard_summary'],
        'stages':len(records), 'fresh_compilations_reused':22}), flush=True)
    return result['exit_code']

if __name__ == '__main__':
    raise SystemExit(main())

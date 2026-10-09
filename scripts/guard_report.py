#!/usr/bin/env python3
"""Run preserved guard suites and emit one structured record per invocation.

Unmodified historical suites use unittest or one of four explicit legacy
formats. The compatibility adapter rejects absent or ambiguous counts instead
of interpreting them as zero. Totals count executions, including tests repeated
by aggregate suites; they are not counts of distinct mathematical claims.
"""
from __future__ import annotations
import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from checked_lean import stop_group

LEGACY_PATTERNS = {
    'test_v30_audit_guards.py': r'^v30 additive audit guards OK: (\d+) tests$',
    'test_v30_contract_guards.py': r'^v30 scope/preservation guard tests OK: (\d+)$',
    'test_v31_audit_guards.py': r'^v31 three-generation audit guards OK: (\d+) tests$',
    'test_v31_contract_guards.py': r'^v31 scope/preservation guard tests OK: (\d+)$',
}
UNITTEST_PATTERN = r'^Ran (\d+) tests? in [0-9.]+s$'


def reported_count(suite: str, text: str) -> tuple[int, str]:
    standard = re.findall(UNITTEST_PATTERN, text, flags=re.MULTILINE)
    custom = re.findall(LEGACY_PATTERNS[suite], text, flags=re.MULTILINE) if suite in LEGACY_PATTERNS else []
    all_legacy = sum(len(re.findall(p, text, flags=re.MULTILINE)) for p in LEGACY_PATTERNS.values())
    if suite in LEGACY_PATTERNS:
        if standard or len(custom) != 1 or all_legacy != 1:
            raise ValueError('missing or ambiguous legacy execution count: ' + suite)
        count, origin = int(custom[0]), 'preserved_legacy_format'
    else:
        if len(standard) != 1 or all_legacy:
            raise ValueError('missing or ambiguous unittest execution count: ' + suite)
        count, origin = int(standard[0]), 'unittest_summary'
    if count <= 0:
        raise ValueError('empty guard suite: ' + suite)
    return count, origin


def file_hash(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_suite(root: Path, suite: Path, output: Path, timeout: float) -> dict:
    log = output / (suite.stem + '.log')
    record_path = output / (suite.stem + '.json')
    if log.exists() or record_path.exists():
        raise ValueError('refusing to replace a prior guard record')
    started = dt.datetime.now(dt.timezone.utc).isoformat()
    before = file_hash(root / suite)
    command = [sys.executable, str(suite)]
    t0 = time.monotonic()
    code = 125
    count = None
    origin = None
    failure = None
    try:
        with log.open('xb') as stream:
            proc = subprocess.Popen(command, cwd=root, stdout=stream, stderr=subprocess.STDOUT,
                                    start_new_session=(os.name == 'posix'))
            try:
                rc = proc.wait(timeout=timeout)
                code = rc if rc >= 0 else 128 - rc
            except subprocess.TimeoutExpired:
                stop_group(proc)
                code = 124
        count, origin = reported_count(suite.name, log.read_text(encoding='utf-8'))
        if before != file_hash(root / suite):
            raise ValueError('guard source changed during execution')
    except Exception as exc:
        failure = f'{type(exc).__name__}: {exc}'
        if code == 0:
            code = 125
    record = {
        'schema_version': 1, 'suite': str(suite), 'source_sha256': before,
        'started_at_utc': started, 'command': command,
        'elapsed_seconds': round(time.monotonic() - t0, 3),
        'exit_code': code, 'execution_count': count, 'count_source': origin,
        'log': log.name, 'log_sha256': file_hash(log) if log.exists() else None,
        'passed': code == 0 and count is not None, 'failure': failure,
    }
    with record_path.open('x', encoding='utf-8') as stream:
        json.dump(record, stream, indent=2)
        stream.write('\n')
    return record


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=Path.cwd())
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--suite', action='append', type=Path)
    parser.add_argument('--timeout', type=float, default=600)
    args = parser.parse_args(argv)
    root = args.root.resolve(strict=True)
    output = args.output.resolve()
    if args.timeout <= 0:
        parser.error('timeout must be positive')
    if output.exists():
        parser.error('output must be a new evidence directory')
    suites = args.suite or [p.relative_to(root) for p in sorted((root / 'scripts').glob('test_*guards.py'))]
    if not suites or len(set(suites)) != len(suites):
        parser.error('suite inventory must be nonempty and contain no duplicates')
    if any(not (root / p).resolve().is_relative_to(root) for p in suites):
        parser.error('guard sources must remain inside the repository')
    output.mkdir(parents=True)
    records = []
    for suite in suites:
        record = run_suite(root, suite, output, args.timeout)
        records.append(record)
        print(json.dumps(record), flush=True)
        if not record['passed']:
            break
    summary = {
        'schema_version': 1, 'requested_suites': [str(p) for p in suites],
        'completed_suites': len(records), 'records': records,
        'all_counts_known': all(r['execution_count'] is not None for r in records),
        'total_executions': sum(r['execution_count'] for r in records) if all(r['execution_count'] is not None for r in records) else None,
        'count_semantics': 'executions, including repetitions in aggregate suites; not distinct claims',
        'passed': len(records) == len(suites) and all(r['passed'] for r in records),
    }
    (output / 'SUMMARY.json').write_text(json.dumps(summary, indent=2) + '\n')
    return 0 if summary['passed'] else 1


if __name__ == '__main__':
    raise SystemExit(main())

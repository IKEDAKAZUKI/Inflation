#!/usr/bin/env python3
"""Compile one source with bounded execution and an immutable, fail-closed receipt.

LEAN_PATH is inherited from the caller. This program never installs a toolchain
or retrieves dependencies. With --output, Lean writes a sibling temporary file.
The previous output is replaced only after successful compilation and unchanged
source verification. A retained older output is explicitly marked unverified
for the failed invocation. Historical verification runners remain unchanged.
"""
from __future__ import annotations
import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time


def sha256(path: Path) -> str | None:
    if not path.is_file():
        return None
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def stop_group(proc: subprocess.Popen[bytes]) -> None:
    """Stop only the process group this invocation created, including descendants."""
    if os.name == 'posix':
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
    else:
        proc.kill()
    proc.wait()


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=Path.cwd())
    parser.add_argument('--lean', default='lean')
    parser.add_argument('--source', type=Path, required=True)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--log', type=Path, required=True)
    parser.add_argument('--receipt', type=Path, required=True)
    parser.add_argument('--timeout', type=float, default=600)
    parser.add_argument('--threads', type=int, default=1)
    args = parser.parse_args(argv)
    if args.timeout <= 0 or args.threads < 1:
        parser.error('timeout and threads must be positive')
    root = args.root.resolve(strict=True)
    source = (root / args.source).resolve(strict=True)
    log = args.log.resolve()
    receipt = args.receipt.resolve()
    target = args.output.resolve() if args.output else None
    paths = [source, log, receipt] + ([target] if target else [])
    if len(set(paths)) != len(paths):
        parser.error('source, log, receipt, and output must be different paths')
    if log.exists() or receipt.exists():
        parser.error('use fresh log and receipt paths; previous evidence is immutable')
    for path in (log, receipt):
        path.parent.mkdir(parents=True, exist_ok=True)
    before = sha256(source)
    old_output = sha256(target) if target else None
    temporary: Path | None = None
    if target:
        target.parent.mkdir(parents=True, exist_ok=True)
        fd, name = tempfile.mkstemp(prefix='.' + target.stem + '-', suffix='.olean', dir=target.parent)
        os.close(fd)
        temporary = Path(name)
        temporary.unlink()  # Success requires the child to create an actual output.
    command = [args.lean, '-j', str(args.threads)]
    if temporary:
        command += ['-o', str(temporary)]
    command.append(str(source.relative_to(root)) if source.is_relative_to(root) else str(source))
    started = dt.datetime.now(dt.timezone.utc).isoformat()
    t0 = time.monotonic()
    child_code: int | None = None
    code = 125
    timed_out = False
    committed = False
    failure: str | None = None
    try:
        with log.open('xb') as stream:
            proc = subprocess.Popen(command, cwd=root, stdout=stream, stderr=subprocess.STDOUT,
                                    start_new_session=(os.name == 'posix'))
            try:
                child_code = proc.wait(timeout=args.timeout)
                code = child_code if child_code >= 0 else 128 - child_code
            except subprocess.TimeoutExpired:
                timed_out = True
                stop_group(proc)
                child_code = proc.returncode
                code = 124
        if code == 0 and before != sha256(source):
            code, failure = 125, 'source changed during compilation'
        if code == 0 and temporary:
            if not temporary.is_file() or temporary.stat().st_size == 0:
                code, failure = 125, 'compiler exited successfully without a nonempty new output'
            else:
                os.replace(temporary, target)
                committed = True
    except Exception as exc:
        code, failure = 125, f'{type(exc).__name__}: {exc}'
    finally:
        if temporary and temporary.exists():
            temporary.unlink()
        record = {
            'schema_version': 1, 'started_at_utc': started,
            'finished_at_utc': dt.datetime.now(dt.timezone.utc).isoformat(),
            'command': command, 'cwd': str(root), 'source': str(source),
            'source_sha256_before': before, 'source_sha256_after': sha256(source),
            'child_exit_code': child_code, 'exit_code': code, 'timed_out': timed_out,
            'elapsed_seconds': round(time.monotonic() - t0, 3),
            'log': str(log), 'log_sha256': sha256(log),
            'output': str(target) if target else None,
            'previous_output_sha256': old_output,
            'output_sha256_after': sha256(target) if target else None,
            'output_committed': committed,
            'output_verified_this_invocation': bool(code == 0 and (target is None or committed)),
            'passed': code == 0, 'failure': failure,
        }
        with receipt.open('x', encoding='utf-8') as stream:
            json.dump(record, stream, indent=2)
            stream.write('\n')
    print(json.dumps({'receipt': str(receipt), 'exit_code': code, 'passed': code == 0}))
    return code


if __name__ == '__main__':
    raise SystemExit(main())

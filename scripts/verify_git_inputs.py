#!/usr/bin/env python3
"""Compare a successful immutable release run with exact committed Git blobs."""
from pathlib import Path
import argparse, hashlib, json, subprocess


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument('--result', type=Path, required=True)
    ap.add_argument('--revision', default='HEAD')
    args = ap.parse_args()
    result = json.loads(args.result.read_text())
    if result.get('passed') is not True or result.get('source_unchanged') is not True:
        raise SystemExit('Only a successful immutable-source release can be published')
    revision = subprocess.check_output(
        ['git', 'rev-parse', '--verify', args.revision + '^{commit}'], text=True).strip()
    inputs = result.get('source_inputs', {})
    if not inputs:
        raise SystemExit('Release has no source-input fingerprints')
    mismatches = []
    for path, expected in sorted(inputs.items()):
        proc = subprocess.run(['git', 'show', revision + ':' + path], capture_output=True)
        if proc.returncode or hashlib.sha256(proc.stdout).hexdigest() != expected:
            mismatches.append(path)
    report = {'revision': revision, 'verified_base_commit': result['base_commit'],
              'source_inputs_checked': len(inputs), 'all_git_blobs_match': not mismatches,
              'mismatches': mismatches}
    print(json.dumps(report, indent=2))
    if mismatches:
        raise SystemExit(1)


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""Check the recorded proof-input bytes; this is NOT a new Lean proof run.
Usage: python3 verification/review-v31-local/verify_snapshot.py [GIT_REVISION]
Without a revision this works in the exported source directory too.
"""
from pathlib import Path
import hashlib, json, subprocess, sys
ROOT = Path(__file__).resolve().parents[2]
receipt = json.loads((Path(__file__).parent/'RESULT.json').read_text())
assert receipt['passed'] and receipt['source_unchanged'], 'Receipt is not successful'
assert receipt['new_kernel_targets'] == 103, 'Unexpected audit scope'
revision = sys.argv[1] if len(sys.argv) > 1 else None
for name, expected in receipt['source_inputs'].items():
    raw = (subprocess.check_output(['git','show',f'{revision}:{name}'],cwd=ROOT)
           if revision else (ROOT/name).read_bytes())
    assert hashlib.sha256(raw).hexdigest() == expected, 'Source mismatch: '+name
for entry in receipt['checks']:
    path = Path(__file__).parent/entry['log']
    assert hashlib.sha256(path.read_bytes()).hexdigest() == entry['log_sha256'], 'Log mismatch: '+entry['log']
print(f'Exact v31 verified input snapshot OK: {len(receipt["source_inputs"])}/'
      f'{len(receipt["source_inputs"])}; 25 log hashes checked; revision={revision or "working tree"}')

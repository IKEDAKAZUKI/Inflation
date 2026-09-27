#!/usr/bin/env python3
"""Expand the losslessly factored source receipt and verify working/Git bytes.
Usage: python3 verification/review-v30-local/verify_snapshot.py [REVISION]
This checks provenance, not a new Lean proof run.
"""
from pathlib import Path
import hashlib, json, subprocess, sys
ROOT=Path(__file__).resolve().parents[2]
record=json.loads((Path(__file__).parent/'RESULT.json').read_text())
base=record['source_input_baseline']
raw=(ROOT/base['path']).read_bytes()
assert hashlib.sha256(raw).hexdigest()==base['sha256'], 'Baseline receipt mismatch'
inputs=json.loads(raw)['source_inputs']
for name in base['excluded_inputs']:
    del inputs[name]
assert not inputs.keys() & record['source_input_delta'].keys(), 'Unexpected override'
inputs.update(record['source_input_delta'])
assert len(inputs)==record['source_input_total']
canonical=json.dumps(inputs,sort_keys=True,separators=(',',':')).encode()
assert hashlib.sha256(canonical).hexdigest()==record['source_input_canonical_sha256']
revision=sys.argv[1] if len(sys.argv)>1 else None
for name, digest in inputs.items():
    data=(subprocess.check_output(['git','show',f'{revision}:{name}'],cwd=ROOT)
          if revision else (ROOT/name).read_bytes())
    assert hashlib.sha256(data).hexdigest()==digest, 'Source mismatch: '+name
print(f'Exact source snapshot OK: {len(inputs)}/{len(inputs)}; revision={revision or "working tree"}')

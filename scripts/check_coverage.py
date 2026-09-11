from pathlib import Path
import re

source = Path('paper/equation_labels.generated.tex').read_text(encoding='utf-8')
expected_sha = Path('paper/MANUSCRIPT_SHA256').read_text(encoding='utf-8').strip()
header = re.search(r'^% GENERATED from manuscript SHA256: ([0-9a-f]{64})$', source, re.M)
if not header or header.group(1) != expected_sha:
    raise SystemExit('Generated label registry provenance does not match MANUSCRIPT_SHA256')
labels = []
for label in re.findall(r'\\label\{(eq:[^}]+)\}', source):
    if label not in labels:
        labels.append(label)
coverage = Path('COVERAGE.md').read_text(encoding='utf-8')
missing = [x for x in labels if f'`{x}`' not in coverage]
if missing:
    print('Missing labels:', *missing, sep='\n  ')
    raise SystemExit(1)
rows = [line for line in coverage.splitlines() if line.startswith('| `eq:')]
if len(rows) != len(labels):
    raise SystemExit(f'Coverage row count mismatch: {len(rows)} rows for {len(labels)} generated manuscript labels')
extra = []
for line in rows:
    m = re.match(r'\| `(eq:[^`]+)` \|', line)
    if m and m.group(1) not in labels:
        extra.append(m.group(1))
if extra:
    print('Coverage labels absent from generated manuscript registry:', *extra, sep='\n  ')
    raise SystemExit(1)
print(f'label provenance SHA256: {expected_sha}')
print(f'coverage registry OK: {len(labels)} / {len(labels)} equation labels')

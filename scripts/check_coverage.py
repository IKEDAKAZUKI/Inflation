from pathlib import Path
import gzip
import hashlib
import re

snapshot_gz = Path('paper/manuscript/main.tex.gz')
if not snapshot_gz.exists():
    raise SystemExit('Missing canonical manuscript snapshot: paper/manuscript/main.tex.gz')

raw = gzip.decompress(snapshot_gz.read_bytes())
actual_sha = hashlib.sha256(raw).hexdigest()
expected_sha = Path('paper/MANUSCRIPT_SHA256').read_text(encoding='utf-8').strip()
if actual_sha != expected_sha:
    raise SystemExit(f'Manuscript SHA mismatch: {actual_sha} != {expected_sha}')

main_tex = raw.decode('utf-8')
labels = []
for label in re.findall(r'\\label\{(eq:[^}]+)\}', main_tex):
    if label not in labels:
        labels.append(label)

# The generated registry is checked as a reproducible by-product, never as the
# source of truth. The source of truth is the committed manuscript snapshot.
generated = Path('paper/equation_labels.generated.tex').read_text(encoding='utf-8')
generated_labels = []
for label in re.findall(r'\\label\{(eq:[^}]+)\}', generated):
    if label not in generated_labels:
        generated_labels.append(label)
if generated_labels != labels:
    raise SystemExit('Generated equation-label registry differs from canonical main.tex snapshot')

coverage = Path('COVERAGE.md').read_text(encoding='utf-8')
missing = [x for x in labels if f'`{x}`' not in coverage]
if missing:
    print('Missing labels:', *missing, sep='\n  ')
    raise SystemExit(1)
rows = [line for line in coverage.splitlines() if line.startswith('| `eq:')]
if len(rows) != len(labels):
    raise SystemExit(f'Coverage row count mismatch: {len(rows)} rows for {len(labels)} manuscript labels')
extra = []
for line in rows:
    m = re.match(r'\| `(eq:[^`]+)` \|', line)
    if m and m.group(1) not in labels:
        extra.append(m.group(1))
if extra:
    print('Coverage labels absent from manuscript:', *extra, sep='\n  ')
    raise SystemExit(1)

print(f'manuscript SHA256: {actual_sha}')
print(f'coverage registry OK: {len(labels)} / {len(labels)} equation labels')

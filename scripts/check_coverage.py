from pathlib import Path
import hashlib
import re

source_path = Path("paper/manuscript/main.tex")
raw = source_path.read_bytes()
expected_sha = Path("paper/MANUSCRIPT_SHA256").read_text(encoding="utf-8").strip()
actual_sha = hashlib.sha256(raw).hexdigest()
if actual_sha != expected_sha:
    raise SystemExit(f"manuscript SHA256 mismatch: {actual_sha} != {expected_sha}")
text = raw.decode("utf-8")
references_path = Path("paper/manuscript/references.bib")
expected_bib_sha = Path("paper/REFERENCES_SHA256").read_text(encoding="utf-8").strip()
actual_bib_sha = hashlib.sha256(references_path.read_bytes()).hexdigest()
if actual_bib_sha != expected_bib_sha:
    raise SystemExit(f"references SHA256 mismatch: {actual_bib_sha} != {expected_bib_sha}")
labels = []
for label in re.findall(r"\\label\{(eq:[^}]+)\}", text):
    if label not in labels:
        labels.append(label)
coverage = Path("COVERAGE.md").read_text(encoding="utf-8")
rows = [line for line in coverage.splitlines() if line.startswith("| `eq:")]
covered = []
for line in rows:
    m = re.match(r"\| `(eq:[^`]+)` \|", line)
    if m:
        covered.append(m.group(1))
missing = [x for x in labels if x not in covered]
extra = [x for x in covered if x not in labels]
if missing:
    raise SystemExit("Missing labels:\n  " + "\n  ".join(missing))
if extra:
    raise SystemExit("Coverage labels absent from manuscript:\n  " + "\n  ".join(extra))
if len(covered) != len(labels):
    raise SystemExit(f"Coverage row count mismatch: {len(covered)} rows for {len(labels)} manuscript labels")
print(f"manuscript SHA256 OK: {actual_sha}")
print(f"references SHA256 OK: {actual_bib_sha}")
print(f"coverage registry OK: {len(labels)} / {len(labels)} equation labels")

# Keep the source-version identity check in the existing manuscript audit.
from check_source_versions import main as check_source_versions
check_source_versions()

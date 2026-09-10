from pathlib import Path

labels = sorted({line.strip() for line in Path('paper/equation_labels.txt').read_text(encoding='utf-8').splitlines() if line.strip()})
coverage = Path('COVERAGE.md').read_text(encoding='utf-8')
missing = [x for x in labels if f'`{x}`' not in coverage]
if missing:
    print('Missing labels:', *missing, sep='\n  ')
    raise SystemExit(1)
rows = [line for line in coverage.splitlines() if line.startswith('| `eq:')]
if len(rows) != len(labels):
    print(f'Coverage row count mismatch: {len(rows)} rows for {len(labels)} labels')
    raise SystemExit(1)
print(f'coverage registry OK: {len(labels)} / {len(labels)} equation labels')

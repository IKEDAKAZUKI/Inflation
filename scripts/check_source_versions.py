#!/usr/bin/env python3
"""Check both requested and canonical sources without claiming proof equivalence."""
from pathlib import Path
import hashlib
import json
import re


def main() -> None:
    registry = json.loads(Path('paper/SOURCE_VERSIONS.json').read_text())
    label_sets = {}
    for name, entry in registry['sources'].items():
        data = Path(entry['path']).read_bytes()
        if hashlib.sha256(data).hexdigest() != entry['sha256']:
            raise SystemExit(f'Source hash mismatch: {name}')
        labels = set(re.findall(r'\\label\{([^}]+)\}', data.decode('utf-8')))
        label_sets[name] = labels
    old, new = label_sets['requested_drive'], label_sets['canonical']
    mapping = registry['renamed_or_reorganized_labels']
    if set(mapping) != old - new:
        raise SystemExit('Requested-source label coverage is incomplete or stale')
    for label, entry in mapping.items():
        if not entry['canonical_labels'] or not set(entry['canonical_labels']) <= new:
            raise SystemExit(f'Unknown canonical mapping for {label}')
    print(f'Source versions OK: {len(old)} requested labels; {len(new)} canonical labels; '
          f'{len(old & new)} shared; {len(mapping)} explicitly mapped. This is a source audit, not a proof count.')


if __name__ == '__main__':
    main()

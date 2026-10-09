"""Four mandatory audit generations; the three-generation validator is preserved.

A successful old v30/v31 log is not evidence for v32. Every target and every
byte of output must occur in the corresponding ordered, complete audit block.
"""
from pathlib import Path
import json
from check_axioms import BEGIN, END, validate, validate_source
from v31_audit import (validate_sources as validate_v31_sources,
                       validate_combined as validate_v31_combined,
                       V31_BEGIN, V31_END)
from v30_audit import V30_BEGIN, V30_END

V32_BEGIN = 'V32_KERNEL_AUDIT_BEGIN'
V32_END = 'V32_KERNEL_AUDIT_END'


def normalize_v32(text: str) -> str:
    return text.replace(V32_BEGIN, BEGIN).replace(V32_END, END)


def validate_sources(root: Path) -> tuple[set[str], set[str], set[str], set[str]]:
    old, v30, v31 = validate_v31_sources(root)
    raw = json.loads((root/'paper/AXIOM_TARGETS_V32.json').read_text(encoding='utf-8'))
    if not isinstance(raw, list) or not raw or any(not isinstance(x, str) for x in raw):
        raise ValueError('Invalid or empty fixed v32 target manifest')
    new = set(raw)
    if len(new) != len(raw) or new & (old | v30 | v31):
        raise ValueError('V32 targets must be unique and disjoint from every older generation')
    source = (root/'AxiomAuditV32.lean').read_text(encoding='utf-8')
    if source.count(V32_BEGIN) != 1 or source.count(V32_END) != 1:
        raise ValueError('Exactly one v32 source begin/end marker is required')
    validate_source(normalize_v32(source), new)
    return old, v30, v31, new


def validate_combined(text: str, old: set[str], v30: set[str],
                      v31: set[str], new: set[str]) -> tuple[int, int, int, int]:
    if not new or new & (old | v30 | v31):
        raise ValueError('Four nonempty disjoint fixed target sets are required')
    markers = (BEGIN, END, V30_BEGIN, V30_END, V31_BEGIN, V31_END, V32_BEGIN, V32_END)
    if any(text.count(m) != 1 for m in markers):
        raise ValueError('All FOUR complete audit blocks must occur exactly once')
    positions = [text.index(m) for m in markers]
    if positions != sorted(positions):
        raise ValueError('Four-generation audit markers are out of order')
    a, b, c = validate_v31_combined(text[:positions[6]], old, v30, v31)
    d = validate(normalize_v32(text[positions[6]:]), new)
    return a, b, c, d

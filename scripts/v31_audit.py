"""Mandatory three-generation audit; both legacy validators remain unchanged.

Every byte belongs to one checked block. A stale v29/v30 success, reordered
blocks, hidden errors, missing declarations, or a fourth injected block fails.
"""
from pathlib import Path
import json
from check_axioms import BEGIN, END, validate, validate_source
from v30_audit import (validate_sources as validate_v30_sources,
                       validate_combined as validate_v30_combined, V30_BEGIN, V30_END)

V31_BEGIN = "V31_KERNEL_AUDIT_BEGIN"
V31_END = "V31_KERNEL_AUDIT_END"


def normalize_v31(text: str) -> str:
    return text.replace(V31_BEGIN, BEGIN).replace(V31_END, END)


def validate_sources(root: Path) -> tuple[set[str], set[str], set[str]]:
    old, v30 = validate_v30_sources(root)
    raw = json.loads((root / "paper/AXIOM_TARGETS_V31.json").read_text(encoding="utf-8"))
    if not isinstance(raw, list) or not raw or any(not isinstance(x, str) for x in raw):
        raise ValueError("Invalid or empty fixed v31 target manifest")
    new = set(raw)
    if len(new) != len(raw) or new & (old | v30):
        raise ValueError("V31 targets must be unique and disjoint from BOTH old target sets")
    source = (root / "AxiomAuditV31.lean").read_text(encoding="utf-8")
    if source.count(V31_BEGIN) != 1 or source.count(V31_END) != 1:
        raise ValueError("Exactly one v31 source begin/end marker is required")
    validate_source(normalize_v31(source), new)
    return old, v30, new


def validate_combined(text: str, old: set[str], v30: set[str], new: set[str]) -> tuple[int, int, int]:
    if not old or not v30 or not new or old & v30 or (old | v30) & new:
        raise ValueError("Three nonempty disjoint fixed target sets are required")
    markers = (BEGIN, END, V30_BEGIN, V30_END, V31_BEGIN, V31_END)
    if any(text.count(m) != 1 for m in markers):
        raise ValueError("All THREE complete audit blocks must occur exactly once")
    positions = [text.index(m) for m in markers]
    if positions != sorted(positions):
        raise ValueError("Three-generation audit markers are out of order")
    split = positions[4]
    a, b = validate_v30_combined(text[:split], old, v30)
    c = validate(normalize_v31(text[split:]), new)
    return a, b, c

"""Additive fixed-target audit. The original 1,971-target audit is not edited.

Both blocks are mandatory, disjoint, and individually checked by the unchanged
legacy fail-closed validators. An old-only successful log cannot pass this audit.
"""
from pathlib import Path
import json
from check_axioms import BEGIN, END, validate, validate_source

V30_BEGIN = "V30_KERNEL_AUDIT_BEGIN"
V30_END = "V30_KERNEL_AUDIT_END"


def normalize_v30(text: str) -> str:
    return text.replace(V30_BEGIN, BEGIN).replace(V30_END, END)


def target_sets(root: Path) -> tuple[set[str], set[str]]:
    result = []
    for name in ("AXIOM_TARGETS.json", "AXIOM_TARGETS_V30.json"):
        targets = json.loads((root / "paper" / name).read_text(encoding="utf-8"))
        if not isinstance(targets, list) or not targets or any(not isinstance(x, str) for x in targets):
            raise ValueError("Invalid or empty fixed target manifest: " + name)
        if len(targets) != len(set(targets)):
            raise ValueError("Duplicate fixed target: " + name)
        result.append(set(targets))
    if result[0] & result[1]:
        raise ValueError("Old and v30 targets must be disjoint")
    return result[0], result[1]


def validate_sources(root: Path) -> tuple[set[str], set[str]]:
    old, new = target_sets(root)
    validate_source((root / "AxiomAudit.lean").read_text(encoding="utf-8"), old)
    source = (root / "AxiomAuditV30.lean").read_text(encoding="utf-8")
    if source.count(V30_BEGIN) != 1 or source.count(V30_END) != 1:
        raise ValueError("Exactly one v30 source begin/end marker is required")
    validate_source(normalize_v30(source), new)
    return old, new


def validate_combined(text: str, old: set[str], new: set[str]) -> tuple[int, int]:
    if not old or not new or old & new:
        raise ValueError("Both disjoint nonempty fixed audit sets are required")
    markers = (BEGIN, END, V30_BEGIN, V30_END)
    if any(text.count(marker) != 1 for marker in markers):
        raise ValueError("Both complete audit blocks must occur exactly once")
    positions = [text.index(marker) for marker in markers]
    if positions != sorted(positions):
        raise ValueError("Combined audit markers are out of order")
    split = positions[2]
    # These two pieces cover EVERY byte, including prefixes/suffixes. Thus
    # errors and dependence messages outside either block are still rejected.
    nold = validate(text[:split], old)
    nnew = validate(normalize_v30(text[split:]), new)
    return nold, nnew

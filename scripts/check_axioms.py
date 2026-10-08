#!/usr/bin/env python3
"""Fail closed on missing, duplicate, truncated, erroneous or unapproved audits."""
from pathlib import Path
import argparse
import collections
import json
import re
from audit_common import lean_code
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BEGIN, END = "AXIOM_AUDIT_BEGIN", "AXIOM_AUDIT_END"

def validate_source(text: str, expected: set[str]) -> int:
    """Reject misplaced active source markers BEFORE loading the Lean library.

    This preflight does not replace the kernel-output audit below. Comments and
    strings are stripped by the same parser used for theorem-target discovery.
    """
    code_lines = lean_code(text).splitlines()
    raw_lines = text.splitlines()
    markers = {BEGIN: [], END: []}
    targets = []
    for index, (raw, code) in enumerate(zip(raw_lines, code_lines)):
        match = re.fullmatch(r"\s*#print\s+axioms\s+([\w.]+)\s*", code)
        if match:
            targets.append((index, match[1]))
        if code.strip() == "#eval IO.println":
            match = re.fullmatch(r'\s*#eval\s+IO\.println\s+"(AXIOM_AUDIT_BEGIN|AXIOM_AUDIT_END)"\s*', raw)
            if match:
                markers[match[1]].append(index)
    if any(len(indices) != 1 for indices in markers.values()):
        raise ValueError("Source audit requires exactly one active begin/end marker")
    begin, end = markers[BEGIN][0], markers[END][0]
    if begin >= end:
        raise ValueError("Source audit markers are out of order")
    if not expected or collections.Counter(name for _, name in targets) != collections.Counter(expected):
        raise ValueError("Source audit targets differ from fixed manifest")
    if any(not begin < index < end for index, _ in targets):
        raise ValueError("Source audit target lies outside begin/end markers")
    return len(targets)

def validate(text: str, expected: set[str]) -> int:
    if text.count(BEGIN) != 1 or text.count(END) != 1 or text.index(BEGIN) >= text.index(END):
        raise ValueError("Missing, duplicate or misplaced audit completion markers")
    if re.search(r"(?im)(?:^|\s)error(?:\(|:)|uses [`']?sorry|sorryAx|Lean\.ofReduceBool|failed|panic|uncaught", text):
        raise ValueError("Lean error or proof escape in audit output")
    region = text.split(BEGIN, 1)[1].split(END, 1)[0]
    pattern = r"['‘]([^'’]+)['’]\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    records = list(re.finditer(pattern, region))
    names = [m[1] for m in records]
    duplicated = [n for n,c in collections.Counter(names).items() if c != 1]
    if duplicated: raise ValueError("Duplicate audit results: " + repr(duplicated))
    if set(names) != expected:
        raise ValueError("Audit set mismatch; missing=" + repr(sorted(expected-set(names))) +
                         "; unexpected=" + repr(sorted(set(names)-expected)))
    if not expected: raise ValueError("Empty expected audit set")
    unknown = set()
    for m in records:
        unknown |= {a.strip() for a in (m[2] or "").split(",") if a.strip()} - ALLOWED
    if unknown: raise ValueError("Unapproved axioms: " + repr(sorted(unknown)))
    # Every dependence message must have been parsed, not just one valid prefix.
    count = len(re.findall(r"depends on axioms:|does not depend on any axioms", text))
    if count != len(records): raise ValueError("Unparsed or out-of-region audit record")
    return len(records)

def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("log", type=Path)
    args = parser.parse_args()
    from v31_audit import validate_sources, validate_combined
    from v32_audit import validate_sources as validate_v32_sources, validate_combined as validate_v32_combined
    from v33_audit import V33_BEGIN, validate_sources as validate_v33_sources, validate_combined as validate_v33_combined
    from v34_audit import V34_BEGIN, validate_sources as validate_v34_sources, validate_combined as validate_v34_combined
    from v35_audit import V35_BEGIN, validate_sources as validate_v35_sources, validate_combined as validate_v35_combined
    from v36_audit import V36_BEGIN, validate_sources as validate_v36_sources, validate_combined as validate_v36_combined
    from v37_audit import V37_BEGIN, validate_sources as validate_v37_sources, validate_combined as validate_v37_combined
    from v38_audit import V38_BEGIN, validate_sources as validate_v38_sources, validate_combined as validate_v38_combined
    from v39_audit import V39_BEGIN, validate_sources as validate_v39_sources, validate_combined as validate_v39_combined
    from v40_audit import V40_BEGIN, validate_sources as validate_v40_sources, validate_combined as validate_v40_combined
    from v41_audit import V41_BEGIN, validate_sources as validate_v41_sources, validate_combined as validate_v41_combined
    from v42_audit import V42_BEGIN, validate_sources as validate_v42_sources, validate_combined as validate_v42_combined
    from v43_audit import V43_BEGIN, validate_sources as validate_v43_sources, validate_combined as validate_v43_combined
    from v44_audit import V44_BEGIN, validate_sources as validate_v44_sources, validate_combined as validate_v44_combined
    from v45_audit import V45_BEGIN, validate_sources as validate_v45_sources, validate_combined as validate_v45_combined
    from v46_audit import V46_BEGIN, validate_sources as validate_v46_sources, validate_combined as validate_v46_combined
    from v47_audit import V47_BEGIN, validate_sources as validate_v47_sources, validate_combined as validate_v47_combined
    try:
        old, v30, v31, new = validate_v32_sources(Path.cwd())
        text = args.log.read_text(encoding="utf-8")
        # Preserve the original four-generation validation, then require the fifth.
        nold, nv30, nv31, nnew = validate_v32_combined(text.split(V33_BEGIN, 1)[0], old, v30, v31, new)
        fixed = validate_v33_sources(Path.cwd())
        counts = validate_v33_combined(text.split(V34_BEGIN, 1)[0], *fixed)
        fixed = validate_v34_sources(Path.cwd())
        counts = validate_v34_combined(text.split(V35_BEGIN, 1)[0], *fixed)
        fixed = validate_v35_sources(Path.cwd())
        counts = validate_v35_combined(text.split(V36_BEGIN, 1)[0], *fixed)
        fixed = validate_v36_sources(Path.cwd())
        counts = validate_v36_combined(text.split(V37_BEGIN, 1)[0], *fixed)
        fixed = validate_v37_sources(Path.cwd())
        counts = validate_v37_combined(text.split(V38_BEGIN, 1)[0], *fixed)
        fixed = validate_v38_sources(Path.cwd())
        counts = validate_v38_combined(text.split(V39_BEGIN, 1)[0], *fixed)
        fixed = validate_v39_sources(Path.cwd())
        counts = validate_v39_combined(text.split(V40_BEGIN, 1)[0], *fixed)
        fixed = validate_v40_sources(Path.cwd())
        counts = validate_v40_combined(text.split(V41_BEGIN, 1)[0], *fixed)
        fixed = validate_v41_sources(Path.cwd())
        counts = validate_v41_combined(text.split(V42_BEGIN, 1)[0], *fixed)
        fixed = validate_v42_sources(Path.cwd())
        counts = validate_v42_combined(text.split(V43_BEGIN, 1)[0], *fixed)
        fixed = validate_v43_sources(Path.cwd())
        counts = validate_v43_combined(text.split(V44_BEGIN, 1)[0], *fixed)
        fixed = validate_v44_sources(Path.cwd())
        counts = validate_v44_combined(text.split(V45_BEGIN, 1)[0], *fixed)
        fixed = validate_v45_sources(Path.cwd())
        counts = validate_v45_combined(text.split(V46_BEGIN, 1)[0], *fixed)
        fixed = validate_v46_sources(Path.cwd())
        counts = validate_v46_combined(text.split(V47_BEGIN, 1)[0], *fixed)
        fixed = validate_v47_sources(Path.cwd())
        counts = validate_v47_combined(text, *fixed)
    except ValueError as exc:
        raise SystemExit(str(exc)) from exc
    print(f"axiom dependency audit OK: {sum(counts)}/{sum(map(len,fixed))} targets; "
          f"legacy={nold}; v30={nv30}; v31={nv31}; v32={nnew}; v33={counts[4]}; v34={counts[5]}; v35={counts[6]}; v36={counts[7]}; v37={counts[8]}; v38={counts[9]}; v39={counts[10]}; v40={counts[11]}; v41={counts[12]}; v42={counts[13]}; v43={counts[14]}; v44={counts[15]}; v45={counts[16]}; v46={counts[17]}; v47={counts[18]}; allowlist={sorted(ALLOWED)}")

if __name__ == "__main__": main()

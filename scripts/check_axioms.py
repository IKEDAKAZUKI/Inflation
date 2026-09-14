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
    target_list = json.loads(Path("paper/AXIOM_TARGETS.json").read_text())
    if len(target_list) != len(set(target_list)): raise SystemExit("Duplicate expected axiom targets")
    source_targets = re.findall(r"(?m)^#print\s+axioms\s+([\w.]+)\s*$", lean_code(Path("AxiomAudit.lean").read_text()))
    if collections.Counter(source_targets) != collections.Counter(target_list):
        raise SystemExit("AxiomAudit.lean differs from fixed target manifest")
    try: n = validate(args.log.read_text(encoding="utf-8"), set(target_list))
    except ValueError as exc: raise SystemExit(str(exc)) from exc
    print(f"axiom dependency audit OK: {n}/{len(target_list)} targets; allowlist={sorted(ALLOWED)}")
if __name__ == "__main__": main()

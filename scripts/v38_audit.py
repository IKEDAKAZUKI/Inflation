"""Require all ten disjoint fixed audit generations without weakening earlier validators."""
from pathlib import Path
import json
from check_axioms import BEGIN, END, validate, validate_source
V38_BEGIN = 'V38_KERNEL_AUDIT_BEGIN'
V38_END = 'V38_KERNEL_AUDIT_END'
PRIOR_COUNTS = (1971,106,103,102,103,55,41,199,90)
NEW_COUNT = 103

def normalize(text: str) -> str:
    return text.replace(V38_BEGIN, BEGIN).replace(V38_END, END)

def validate_new_region(text: str, expected: set[str]) -> int:
    if text.count(V38_BEGIN) != 1 or text.count(V38_END) != 1:
        raise ValueError('Exactly one complete v38 output block is required')
    return validate(normalize(text), expected)

def validate_new_sources(root: Path, prior=()) -> set[str]:
    raw = json.loads((root/'paper/AXIOM_TARGETS_V38.json').read_text())
    if not isinstance(raw,list) or len(raw)!=NEW_COUNT or any(not isinstance(n,str) or not n for n in raw):
        raise ValueError('The fixed v38 manifest requires 103 named targets')
    names = set(raw)
    if len(names)!=len(raw) or (prior and names & set.union(*prior)):
        raise ValueError('V38 audit targets must be unique and disjoint from every earlier generation')
    source = (root/'AxiomAuditV38.lean').read_text()
    if source.count(V38_BEGIN)!=1 or source.count(V38_END)!=1:
        raise ValueError('Exactly one v38 source begin/end marker is required')
    validate_source(normalize(source),names)
    return names

def validate_sources(root: Path) -> tuple[set[str], ...]:
    from v37_audit import validate_sources as validate_previous
    prior=validate_previous(root)
    if tuple(map(len,prior)) != PRIOR_COUNTS:
        raise ValueError('A protected earlier generation changed')
    return (*prior,validate_new_sources(root,prior))

def split_new_block(text: str) -> tuple[str,str]:
    if text.count(V38_BEGIN)!=1 or text.count(V38_END)!=1:
        raise ValueError('The tenth block is missing, duplicated or incomplete')
    if text.index(V38_BEGIN)>=text.index(V38_END):
        raise ValueError('The tenth block is out of order')
    before,after=text.split(V38_BEGIN,1)
    return before,V38_BEGIN+after

def validate_combined(text: str, *fixed: set[str]) -> tuple[int,...]:
    from v37_audit import validate_combined as validate_previous
    if len(fixed)!=10 or any(not s for s in fixed) or sum(map(len,fixed))!=len(set.union(*fixed)):
        raise ValueError('Ten nonempty disjoint fixed target sets are mandatory')
    if tuple(map(len,fixed))!=(*PRIOR_COUNTS,NEW_COUNT):
        raise ValueError('The complete fixed 2873-target scope is required')
    before,after=split_new_block(text)
    return (*validate_previous(before,*fixed[:9]),validate_new_region(after,fixed[9]))

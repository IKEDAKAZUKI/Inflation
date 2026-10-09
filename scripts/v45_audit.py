"""Mandatory seventeenth fixed audit generation, preserving all earlier validators."""
from pathlib import Path
import json
from check_axioms import BEGIN,END,validate,validate_source
V45_BEGIN='V45_KERNEL_AUDIT_BEGIN'
V45_END='V45_KERNEL_AUDIT_END'
PRIOR_COUNTS=(1971, 106, 103, 102, 103, 55, 41, 199, 90, 103, 233, 412, 102, 276, 351, 279)
NEW_COUNT=36

def normalize(text):return text.replace(V45_BEGIN,BEGIN).replace(V45_END,END)
def validate_new_region(text,expected):
    if text.count(V45_BEGIN)!=1 or text.count(V45_END)!=1:
        raise ValueError('Exactly one complete v45 output block is required')
    return validate(normalize(text),expected)
def validate_new_sources(root,prior=()):
    raw=json.loads((root/'paper/AXIOM_TARGETS_V45.json').read_text())
    if not isinstance(raw,list) or len(raw)!=NEW_COUNT or any(not isinstance(n,str) or not n for n in raw):
        raise ValueError('The complete fixed v45 named target set is required')
    names=set(raw)
    if len(names)!=len(raw) or (prior and names & set.union(*prior)):
        raise ValueError('V45 targets must be unique and disjoint from all earlier generations')
    source=(root/'AxiomAuditV45.lean').read_text()
    if source.count(V45_BEGIN)!=1 or source.count(V45_END)!=1:
        raise ValueError('Exactly one active v45 source block is required')
    validate_source(normalize(source),names)
    return names

def validate_sources(root):
    from v44_audit import validate_sources as previous
    prior=previous(root)
    if tuple(map(len,prior))!=PRIOR_COUNTS:
        raise ValueError('A protected earlier generation changed')
    return (*prior,validate_new_sources(root,prior))
def split_new_block(text):
    if text.count(V45_BEGIN)!=1 or text.count(V45_END)!=1:
        raise ValueError('The seventeenth block is missing, duplicated or incomplete')
    if text.index(V45_BEGIN)>=text.index(V45_END):
        raise ValueError('The seventeenth block is out of order')
    before,after=text.split(V45_BEGIN,1)
    return before,V45_BEGIN+after

def validate_combined(text,*fixed):
    from v44_audit import validate_combined as previous
    if len(fixed)!=17 or any(not s for s in fixed) or sum(map(len,fixed))!=len(set.union(*fixed)):
        raise ValueError('Seventeen nonempty disjoint fixed sets are mandatory')
    if tuple(map(len,fixed))!=(*PRIOR_COUNTS,NEW_COUNT):
        raise ValueError('The complete 4562-target scope is required')
    before,after=split_new_block(text)
    return (*previous(before,*fixed[:16]),validate_new_region(after,fixed[16]))

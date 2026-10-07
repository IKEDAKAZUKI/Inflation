"""Mandatory fifteenth fixed audit generation, preserving all earlier validators."""
from pathlib import Path
import json
from check_axioms import BEGIN,END,validate,validate_source
V43_BEGIN='V43_KERNEL_AUDIT_BEGIN'
V43_END='V43_KERNEL_AUDIT_END'
PRIOR_COUNTS=(1971, 106, 103, 102, 103, 55, 41, 199, 90, 103, 233, 412, 102, 276)
NEW_COUNT=351

def normalize(text):return text.replace(V43_BEGIN,BEGIN).replace(V43_END,END)
def validate_new_region(text,expected):
    if text.count(V43_BEGIN)!=1 or text.count(V43_END)!=1:
        raise ValueError('Exactly one complete v43 output block is required')
    return validate(normalize(text),expected)
def validate_new_sources(root,prior=()):
    raw=json.loads((root/'paper/AXIOM_TARGETS_V43.json').read_text())
    if not isinstance(raw,list) or len(raw)!=NEW_COUNT or any(not isinstance(n,str) or not n for n in raw):
        raise ValueError('The complete fixed v43 named target set is required')
    names=set(raw)
    if len(names)!=len(raw) or (prior and names & set.union(*prior)):
        raise ValueError('V43 targets must be unique and disjoint from all earlier generations')
    source=(root/'AxiomAuditV43.lean').read_text()
    if source.count(V43_BEGIN)!=1 or source.count(V43_END)!=1:
        raise ValueError('Exactly one active v43 source block is required')
    validate_source(normalize(source),names)
    return names

def validate_sources(root):
    from v42_audit import validate_sources as previous
    prior=previous(root)
    if tuple(map(len,prior))!=PRIOR_COUNTS:
        raise ValueError('A protected earlier generation changed')
    return (*prior,validate_new_sources(root,prior))
def split_new_block(text):
    if text.count(V43_BEGIN)!=1 or text.count(V43_END)!=1:
        raise ValueError('The fifteenth block is missing, duplicated or incomplete')
    if text.index(V43_BEGIN)>=text.index(V43_END):
        raise ValueError('The fifteenth block is out of order')
    before,after=text.split(V43_BEGIN,1)
    return before,V43_BEGIN+after

def validate_combined(text,*fixed):
    from v42_audit import validate_combined as previous
    if len(fixed)!=15 or any(not s for s in fixed) or sum(map(len,fixed))!=len(set.union(*fixed)):
        raise ValueError('Fifteen nonempty disjoint fixed sets are mandatory')
    if tuple(map(len,fixed))!=(*PRIOR_COUNTS,NEW_COUNT):
        raise ValueError('The complete 4247-target scope is required')
    before,after=split_new_block(text)
    return (*previous(before,*fixed[:14]),validate_new_region(after,fixed[14]))

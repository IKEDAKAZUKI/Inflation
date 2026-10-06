"""Mandatory fourteenth fixed audit generation, preserving all earlier validators."""
from pathlib import Path
import json
from check_axioms import BEGIN,END,validate,validate_source
V42_BEGIN='V42_KERNEL_AUDIT_BEGIN'
V42_END='V42_KERNEL_AUDIT_END'
PRIOR_COUNTS=(1971, 106, 103, 102, 103, 55, 41, 199, 90, 103, 233, 412, 102)
NEW_COUNT=276

def normalize(text):return text.replace(V42_BEGIN,BEGIN).replace(V42_END,END)
def validate_new_region(text,expected):
    if text.count(V42_BEGIN)!=1 or text.count(V42_END)!=1:
        raise ValueError('Exactly one complete v42 output block is required')
    return validate(normalize(text),expected)
def validate_new_sources(root,prior=()):
    raw=json.loads((root/'paper/AXIOM_TARGETS_V42.json').read_text())
    if not isinstance(raw,list) or len(raw)!=NEW_COUNT or any(not isinstance(n,str) or not n for n in raw):
        raise ValueError('The complete fixed v42 named target set is required')
    names=set(raw)
    if len(names)!=len(raw) or (prior and names & set.union(*prior)):
        raise ValueError('V42 targets must be unique and disjoint from all earlier generations')
    source=(root/'AxiomAuditV42.lean').read_text()
    if source.count(V42_BEGIN)!=1 or source.count(V42_END)!=1:
        raise ValueError('Exactly one active v42 source block is required')
    validate_source(normalize(source),names)
    return names

def validate_sources(root):
    from v41_audit import validate_sources as previous
    prior=previous(root)
    if tuple(map(len,prior))!=PRIOR_COUNTS:
        raise ValueError('A protected earlier generation changed')
    return (*prior,validate_new_sources(root,prior))
def split_new_block(text):
    if text.count(V42_BEGIN)!=1 or text.count(V42_END)!=1:
        raise ValueError('The fourteenth block is missing, duplicated or incomplete')
    if text.index(V42_BEGIN)>=text.index(V42_END):
        raise ValueError('The fourteenth block is out of order')
    before,after=text.split(V42_BEGIN,1)
    return before,V42_BEGIN+after

def validate_combined(text,*fixed):
    from v41_audit import validate_combined as previous
    if len(fixed)!=14 or any(not s for s in fixed) or sum(map(len,fixed))!=len(set.union(*fixed)):
        raise ValueError('Fourteen nonempty disjoint fixed sets are mandatory')
    if tuple(map(len,fixed))!=(*PRIOR_COUNTS,NEW_COUNT):
        raise ValueError('The complete 3896-target scope is required')
    before,after=split_new_block(text)
    return (*previous(before,*fixed[:13]),validate_new_region(after,fixed[13]))

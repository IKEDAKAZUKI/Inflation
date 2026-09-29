"""Require five complete audit generations while preserving the v32 validator."""
from pathlib import Path
import json
from check_axioms import BEGIN, END, validate, validate_source
from v30_audit import V30_BEGIN, V30_END
from v31_audit import V31_BEGIN, V31_END
from v32_audit import (V32_BEGIN, V32_END, validate_sources as validate_v32_sources,
                       validate_combined as validate_v32_combined)
V33_BEGIN='V33_KERNEL_AUDIT_BEGIN'
V33_END='V33_KERNEL_AUDIT_END'

def normalize_v33(text: str) -> str:
    return text.replace(V33_BEGIN,BEGIN).replace(V33_END,END)

def validate_sources(root: Path) -> tuple[set[str],set[str],set[str],set[str],set[str]]:
    prior=validate_v32_sources(root)
    raw=json.loads((root/'paper/AXIOM_TARGETS_V33.json').read_text())
    if not isinstance(raw,list) or not raw or any(not isinstance(x,str) for x in raw):
        raise ValueError('Invalid or empty v33 target manifest')
    new=set(raw)
    if len(new)!=len(raw) or new & set.union(*prior):
        raise ValueError('V33 targets must be unique and disjoint from all older targets')
    source=(root/'AxiomAuditV33.lean').read_text()
    if source.count(V33_BEGIN)!=1 or source.count(V33_END)!=1:
        raise ValueError('Exactly one v33 source begin/end marker is required')
    validate_source(normalize_v33(source),new)
    return (*prior,new)

def validate_combined(text: str,old: set[str],v30: set[str],v31: set[str],v32: set[str],new: set[str]) -> tuple[int,int,int,int,int]:
    if not new or new & (old|v30|v31|v32):
        raise ValueError('Five nonempty disjoint fixed target sets are required')
    markers=(BEGIN,END,V30_BEGIN,V30_END,V31_BEGIN,V31_END,V32_BEGIN,V32_END,V33_BEGIN,V33_END)
    if any(text.count(m)!=1 for m in markers):
        raise ValueError('All FIVE complete audit blocks must occur exactly once')
    positions=[text.index(m) for m in markers]
    if positions!=sorted(positions):
        raise ValueError('Five-generation audit blocks are out of order')
    prior=validate_v32_combined(text[:positions[8]],old,v30,v31,v32)
    count=validate(normalize_v33(text[positions[8]:]),new)
    return (*prior,count)

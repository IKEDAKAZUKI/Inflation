"""Require seven fixed audit generations without weakening any older validator."""
from pathlib import Path
import json
from check_axioms import BEGIN, END, validate, validate_source
from v30_audit import V30_BEGIN, V30_END
from v31_audit import V31_BEGIN, V31_END
from v32_audit import V32_BEGIN, V32_END
from v33_audit import V33_BEGIN,V33_END
from v34_audit import (V34_BEGIN, V34_END, validate_sources as validate_v34_sources,
                       validate_combined as validate_v34_combined)
V35_BEGIN='V35_KERNEL_AUDIT_BEGIN'
V35_END='V35_KERNEL_AUDIT_END'

def normalize_v35(text: str) -> str:
    return text.replace(V35_BEGIN, BEGIN).replace(V35_END, END)

def validate_sources(root: Path) -> tuple[set[str], ...]:
    prior=validate_v34_sources(root)
    raw=json.loads((root/'paper/AXIOM_TARGETS_V35.json').read_text())
    if not isinstance(raw,list) or not raw or any(not isinstance(x,str) for x in raw):
        raise ValueError('Invalid or empty v35 target manifest')
    new=set(raw)
    if len(new)!=len(raw) or new & set.union(*prior):
        raise ValueError('V35 targets must be unique and disjoint from all older targets')
    source=(root/'AxiomAuditV35.lean').read_text()
    if source.count(V35_BEGIN)!=1 or source.count(V35_END)!=1:
        raise ValueError('Exactly one v35 source begin/end marker is required')
    validate_source(normalize_v35(source),new)
    return (*prior,new)

def validate_combined(text: str, *fixed: set[str]) -> tuple[int, ...]:
    if len(fixed)!=7 or any(not s for s in fixed) or sum(map(len,fixed))!=len(set.union(*fixed)):
        raise ValueError('Seven nonempty disjoint fixed target sets are required')
    markers=(BEGIN,END,V30_BEGIN,V30_END,V31_BEGIN,V31_END,V32_BEGIN,V32_END,
             V33_BEGIN,V33_END,V34_BEGIN,V34_END,V35_BEGIN,V35_END)
    if any(text.count(m)!=1 for m in markers):
        raise ValueError('All SEVEN complete audit blocks must occur exactly once')
    positions=[text.index(m) for m in markers]
    if positions!=sorted(positions):
        raise ValueError('Seven-generation audit blocks are out of order')
    prior=validate_v34_combined(text[:positions[12]],*fixed[:6])
    count=validate(normalize_v35(text[positions[12]:]),fixed[6])
    return (*prior,count)

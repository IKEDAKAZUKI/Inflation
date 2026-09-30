"""Require six fixed audit generations without weakening any older validator."""
from pathlib import Path
import json
from check_axioms import BEGIN, END, validate, validate_source
from v30_audit import V30_BEGIN, V30_END
from v31_audit import V31_BEGIN, V31_END
from v32_audit import V32_BEGIN, V32_END
from v33_audit import (V33_BEGIN, V33_END, validate_sources as validate_v33_sources,
                       validate_combined as validate_v33_combined)
V34_BEGIN='V34_KERNEL_AUDIT_BEGIN'
V34_END='V34_KERNEL_AUDIT_END'

def normalize_v34(text: str) -> str:
    return text.replace(V34_BEGIN, BEGIN).replace(V34_END, END)

def validate_sources(root: Path) -> tuple[set[str], ...]:
    prior=validate_v33_sources(root)
    raw=json.loads((root/'paper/AXIOM_TARGETS_V34.json').read_text())
    if not isinstance(raw,list) or not raw or any(not isinstance(x,str) for x in raw):
        raise ValueError('Invalid or empty v34 target manifest')
    new=set(raw)
    if len(new)!=len(raw) or new & set.union(*prior):
        raise ValueError('V34 targets must be unique and disjoint from all older targets')
    source=(root/'AxiomAuditV34.lean').read_text()
    if source.count(V34_BEGIN)!=1 or source.count(V34_END)!=1:
        raise ValueError('Exactly one v34 source begin/end marker is required')
    validate_source(normalize_v34(source),new)
    return (*prior,new)

def validate_combined(text: str, *fixed: set[str]) -> tuple[int, ...]:
    if len(fixed)!=6 or any(not s for s in fixed) or sum(map(len,fixed))!=len(set.union(*fixed)):
        raise ValueError('Six nonempty disjoint fixed target sets are required')
    markers=(BEGIN,END,V30_BEGIN,V30_END,V31_BEGIN,V31_END,V32_BEGIN,V32_END,
             V33_BEGIN,V33_END,V34_BEGIN,V34_END)
    if any(text.count(m)!=1 for m in markers):
        raise ValueError('All SIX complete audit blocks must occur exactly once')
    positions=[text.index(m) for m in markers]
    if positions!=sorted(positions):
        raise ValueError('Six-generation audit blocks are out of order')
    prior=validate_v33_combined(text[:positions[10]],*fixed[:5])
    count=validate(normalize_v34(text[positions[10]:]),fixed[5])
    return (*prior,count)

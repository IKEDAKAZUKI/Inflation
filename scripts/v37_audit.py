"""Require nine complete, disjoint fixed audit generations."""
from pathlib import Path
import json
from check_axioms import BEGIN, END, validate, validate_source
from v30_audit import V30_BEGIN,V30_END
from v31_audit import V31_BEGIN,V31_END
from v32_audit import V32_BEGIN,V32_END
from v33_audit import V33_BEGIN,V33_END
from v34_audit import V34_BEGIN,V34_END
from v35_audit import V35_BEGIN,V35_END
from v36_audit import V36_BEGIN,V36_END,validate_sources as validate_v36_sources,validate_combined as validate_v36_combined
V37_BEGIN='V37_KERNEL_AUDIT_BEGIN'
V37_END='V37_KERNEL_AUDIT_END'

def normalize_v37(text: str) -> str:
    return text.replace(V37_BEGIN,BEGIN).replace(V37_END,END)

def validate_sources(root: Path) -> tuple[set[str], ...]:
    prior=validate_v36_sources(root)
    raw=json.loads((root/'paper/AXIOM_TARGETS_V37.json').read_text())
    if not isinstance(raw,list) or not raw or any(not isinstance(x,str) for x in raw):
        raise ValueError('Invalid or empty v37 manifest')
    new=set(raw)
    if len(new)!=len(raw) or new & set.union(*prior):
        raise ValueError('V37 targets must be unique and disjoint')
    source=(root/'AxiomAuditV37.lean').read_text()
    if source.count(V37_BEGIN)!=1 or source.count(V37_END)!=1:
        raise ValueError('Exactly one v37 source begin/end marker is required')
    validate_source(normalize_v37(source),new)
    return (*prior,new)

def validate_combined(text: str,*fixed: set[str]) -> tuple[int,...]:
    if len(fixed)!=9 or any(not s for s in fixed) or sum(map(len,fixed))!=len(set.union(*fixed)):
        raise ValueError('Nine nonempty disjoint fixed target sets are required')
    markers=(BEGIN,END,V30_BEGIN,V30_END,V31_BEGIN,V31_END,V32_BEGIN,V32_END,
      V33_BEGIN,V33_END,V34_BEGIN,V34_END,V35_BEGIN,V35_END,V36_BEGIN,V36_END,V37_BEGIN,V37_END)
    if any(text.count(m)!=1 for m in markers):
        raise ValueError('All NINE complete blocks must occur exactly once')
    positions=[text.index(m) for m in markers]
    if positions!=sorted(positions):raise ValueError('Nine-generation blocks are out of order')
    prior=validate_v36_combined(text[:positions[16]],*fixed[:8])
    return (*prior,validate(normalize_v37(text[positions[16]:]),fixed[8]))

"""Require eight complete fixed audit generations, retaining all older validators."""
from pathlib import Path
import json
from check_axioms import BEGIN, END, validate, validate_source
from v30_audit import V30_BEGIN,V30_END
from v31_audit import V31_BEGIN,V31_END
from v32_audit import V32_BEGIN,V32_END
from v33_audit import V33_BEGIN,V33_END
from v34_audit import V34_BEGIN,V34_END
from v35_audit import V35_BEGIN,V35_END,validate_sources as validate_v35_sources,validate_combined as validate_v35_combined
V36_BEGIN='V36_KERNEL_AUDIT_BEGIN'
V36_END='V36_KERNEL_AUDIT_END'
def normalize_v36(text: str) -> str:
    return text.replace(V36_BEGIN,BEGIN).replace(V36_END,END)
def validate_sources(root: Path) -> tuple[set[str], ...]:
    prior=validate_v35_sources(root)
    raw=json.loads((root/'paper/AXIOM_TARGETS_V36.json').read_text())
    if not isinstance(raw,list) or not raw or any(not isinstance(x,str) for x in raw):
        raise ValueError('Invalid or empty v36 manifest')
    new=set(raw)
    if len(new)!=len(raw) or new & set.union(*prior):
        raise ValueError('V36 targets must be unique and disjoint')
    source=(root/'AxiomAuditV36.lean').read_text()
    if source.count(V36_BEGIN)!=1 or source.count(V36_END)!=1:
        raise ValueError('Exactly one v36 source begin/end marker is required')
    validate_source(normalize_v36(source),new)
    return (*prior,new)
def validate_combined(text: str,*fixed: set[str]) -> tuple[int,...]:
    if len(fixed)!=8 or any(not s for s in fixed) or sum(map(len,fixed))!=len(set.union(*fixed)):
        raise ValueError('Eight nonempty disjoint fixed target sets are required')
    markers=(BEGIN,END,V30_BEGIN,V30_END,V31_BEGIN,V31_END,V32_BEGIN,V32_END,V33_BEGIN,V33_END,V34_BEGIN,V34_END,V35_BEGIN,V35_END,V36_BEGIN,V36_END)
    if any(text.count(m)!=1 for m in markers):
        raise ValueError('All EIGHT complete blocks must occur exactly once')
    positions=[text.index(m) for m in markers]
    if positions!=sorted(positions):raise ValueError('Eight-generation blocks are out of order')
    prior=validate_v35_combined(text[:positions[14]],*fixed[:7])
    return (*prior,validate(normalize_v36(text[positions[14]:]),fixed[7]))

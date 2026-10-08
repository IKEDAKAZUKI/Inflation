#!/usr/bin/env python3
"""Verify the explicit observation-domain revision against the archived manuscript."""
from pathlib import Path
import hashlib,json,difflib
RECORD='paper/REVIEW_V47_MANUSCRIPT_DERIVATION.json'
ORIGINAL_SHA='9067ea64cdd2518049ec2b4a5eb4a3a293bc74f1316d77720c0cd568df3917cd'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def check(root):
    d=json.loads((root/RECORD).read_text())
    if d['source']!='paper/versions/drive-20260910-manuscript.tex' or d['source_sha256']!=ORIGINAL_SHA:
        raise ValueError('Original manuscript source changed')
    source=root/d['source'];target=root/d['revision']
    if sha(source)!=ORIGINAL_SHA:raise ValueError('Archived manuscript changed')
    text=source.read_text();revised=text
    if len(d['replacements'])!=3:raise ValueError('Unexpected manuscript revision scope')
    for r in d['replacements']:
        if revised.count(r['original'])!=1:raise ValueError('Ambiguous original manuscript passage')
        revised=revised.replace(r['original'],r['replacement'])
    if target.read_text()!=revised or sha(target)!=d['revision_sha256']:
        raise ValueError('Manuscript revision does not match its exact derivation')
    patch=''.join(difflib.unified_diff(text.splitlines(keepends=True),revised.splitlines(keepends=True),
        fromfile=d['source'],tofile=d['revision']))
    if target.with_suffix('.patch').read_text()!=patch:raise ValueError('Manuscript patch changed')
    for k in ['original_source_modified','physical_parameters_or_preparation_modified','Theorem2_modified','pdf_compiled']:
        if d[k] is not False:raise ValueError('Unsupported manuscript action: '+k)
    for token in ['$N\\in[N_\\Lambda,6]$','N=-441/80','$x_i=250$','$x_\\Lambda=20$']:
        if token not in revised:raise ValueError('Required observation-domain statement missing')
    start='\\begin{theorem}[Ultraviolet state convergence and channel periodicity]'
    def theorem2(s):return s[s.index(start):s.index('\\end{theorem}',s.index(start))+len('\\end{theorem}')]
    if theorem2(text)!=theorem2(revised):raise ValueError('Theorem 2 was changed')
    return {'original_source_preserved':True,'Theorem2_preserved':True,'explicit_observation_domain':True,
        'certified_early_transient_disclosed':True,'revision_sha256':d['revision_sha256'],'compiled_PDF':False}
if __name__=='__main__':print(json.dumps(check(Path.cwd()),indent=2))

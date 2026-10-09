#!/usr/bin/env python3
"""Mutation tests run on a temporary COPY; production sources never change."""
from pathlib import Path
import json, shutil, tempfile
from check_v30_contracts import check, MODULES

def main() -> None:
    root=Path.cwd()
    inventory=json.loads((root/'verification/review-v29-release/RESULT.json').read_text())['source_inputs']
    paths=set(inventory)|set(MODULES)|{
        'verification/review-v29-release/RESULT.json','paper/AXIOM_TARGETS_V30.json',
        'paper/REVIEW_V30_MODULES.json','AxiomAuditV30.lean','paper/REVIEW_V30_ACCEPTANCE.json'}
    with tempfile.TemporaryDirectory(prefix='inflation-v30-scope-') as d:
        copy=Path(d)
        for name in paths:
            dst=copy/name;dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(root/name,dst)
        check(copy);count=1
        def rejects(name, change):
            nonlocal count
            p=copy/name; original=p.read_bytes();p.write_bytes(change(original))
            try:
                try: check(copy)
                except (ValueError,FileNotFoundError,json.JSONDecodeError): count+=1
                else: raise AssertionError('Mutation was accepted: '+name)
            finally: p.write_bytes(original)
        rejects('verification/review-v29-release/RESULT.json',lambda b:b+b' ')
        rejects('paper/AXIOM_TARGETS.json',lambda b:json.dumps(json.loads(b)[1:]).encode())
        for name in ('Mukanov/Bosonic/PureLossLocal.lean','Mukanov/Bosonic/LocalNegativity.lean',
                     'paper/versions/drive-20260910-manuscript.tex','lean-toolchain','.github/workflows/lean.yml'):
            rejects(name,lambda b:b+b'\n')
        rejects('scripts/check_axioms.py',lambda b:b.replace(b'if not expected:',b'if False:'))
        rejects('paper/AXIOM_TARGETS_V30.json',lambda b:json.dumps(json.loads(b)[1:]).encode())
        rejects('paper/AXIOM_TARGETS_V30.json',lambda b:json.dumps(json.loads(b)+json.loads(b)[:1]).encode())
        rejects('paper/REVIEW_V30_MODULES.json',lambda b:json.dumps(json.loads(b)[1:]).encode())
        rejects('AxiomAuditV30.lean',lambda b:b+b'#eval IO.println "forged"\n')
        rejects('Mukanov/Paper/ReviewV30Spec.lean',lambda b:b.replace(b'(T : FockTraceClass \xe2\x84\x95),',b'(T : FockTraceClass \xe2\x84\x95), False \xe2\x86\x92'))
        rejects('Mukanov/Paper/ReviewV30Spec.lean',lambda b:b.replace(b'(h0 : 0 \xe2\x89\xa4 \xce\xb7)',b'(h0 : 0 < \xce\xb7)'))
        rejects('Mukanov/Paper/ReviewV30Spec.lean',lambda b:b.replace(b'\xe2\x88\x80 (I : Set \xe2\x84\x9d)',b'\xe2\x88\x80 (I : Set \xe2\x84\x9d) (_ : I = Set.univ)'))
        rejects('Mukanov.lean',lambda b:b.replace(b'import Mukanov.Paper.ReviewV30Spec',b'-- import Mukanov.Paper.ReviewV30Spec'))
        rejects('Mukanov/Bosonic/Weyl.lean',lambda b:b+b'\nnamespace Mukanov.Bosonic\ndef unaudited := 1\nend Mukanov.Bosonic\n')
        rejects('paper/REVIEW_V30_ACCEPTANCE.json',lambda b:b.replace(b'"full_paper_formalization": false',b'"full_paper_formalization": true'))
        rejects('scripts/prepare_release_audit.py',lambda b:b.replace(b'"AxiomAuditV30.lean"',b'"old_only.lean"'))
        rejects('scripts/check_axioms.py',lambda b:b.replace(b'validate_combined',b'old_only'))
        print(f'v30 scope/preservation guard tests OK: {count}')
if __name__=='__main__':main()

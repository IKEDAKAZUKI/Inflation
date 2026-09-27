#!/usr/bin/env python3
"""Mutation checks use a temporary COPY, never production proof sources."""
from pathlib import Path
import json, shutil, tempfile
from check_v31_contracts import check, baseline_inputs, MODULES, PENDING


def main() -> None:
    root = Path.cwd()
    paths = set(baseline_inputs(root)) | set(MODULES) | {
        'verification/review-v29-release/RESULT.json',
        'verification/review-v30-local/RESULT.json',
        'paper/AXIOM_TARGETS_V31.json', 'paper/REVIEW_V31_MODULES.json',
        'paper/REVIEW_V31_ACCEPTANCE.json', 'AxiomAuditV31.lean'}
    with tempfile.TemporaryDirectory(prefix='inflation-v31-scope-') as d:
        copy = Path(d)
        for name in paths:
            dst = copy/name
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(root/name, dst)
        check(copy)
        count = 1
        def rejects(name, change):
            nonlocal count
            p = copy/name
            original = p.read_bytes()
            mutated = change(original)
            assert original != mutated, 'Ineffective mutation: ' + name
            p.write_bytes(mutated)
            try:
                try:
                    check(copy)
                except (ValueError, FileNotFoundError, json.JSONDecodeError):
                    count += 1
                else:
                    raise AssertionError('Mutation was accepted: ' + name)
            finally:
                p.write_bytes(original)
        rejects('verification/review-v30-local/RESULT.json', lambda b:b+b' ')
        for name in ('Mukanov/Bosonic/PureLossWeyl.lean', 'Mukanov/Bosonic/PhysicalTimeDivisibility.lean',
                     'Mukanov/Bosonic/LocalNegativity.lean', 'scripts/v30_audit.py',
                     'scripts/check_v30_contracts.py', 'AxiomAudit.lean', 'AxiomAuditV30.lean',
                     'paper/versions/drive-20260910-manuscript.tex', 'lake-manifest.json',
                     'lean-toolchain', '.github/workflows/lean.yml'):
            rejects(name, lambda b:b+b'\n')
        rejects('paper/AXIOM_TARGETS_V31.json', lambda b:json.dumps(json.loads(b)[1:]).encode())
        rejects('paper/AXIOM_TARGETS_V31.json', lambda b:json.dumps(json.loads(b)+json.loads(b)[:1]).encode())
        rejects('paper/REVIEW_V31_MODULES.json', lambda b:json.dumps(json.loads(b)[1:]).encode())
        rejects('AxiomAuditV31.lean', lambda b:b+b'#eval IO.println "untracked"\n')
        rejects('Mukanov/Paper/ReviewV31Spec.lean', lambda b:b.replace(
            '∀ T S : FockTraceClass ℕ,'.encode(), '∀ T S : FockTraceClass ℕ, False →'.encode()))
        rejects('Mukanov/Paper/ReviewV31Spec.lean', lambda b:b.replace(
            '(hη0 : 0 ≤ η)'.encode(), '(hη0 : 0 < η)'.encode()))
        rejects('Mukanov/Paper/ReviewV31Spec.lean', lambda b:b.replace(
            '(∀ ξ : WeylSpace,'.encode(), '(∀ ξ : WeylSpace, ξ = 0 →'.encode()))
        rejects('Mukanov/Paper/ReviewV31Spec.lean', lambda b:b.replace(
            '∀ C D : FockChannel ℕ ℕ,'.encode(), '∀ C D : FockChannel ℕ ℕ, C = D →'.encode()))
        rejects('Mukanov.lean', lambda b:b.replace(
            b'import Mukanov.Paper.ReviewV31Spec', b'-- import Mukanov.Paper.ReviewV31Spec'))
        rejects('Mukanov/Bosonic/CharacteristicUniqueness.lean', lambda b:b+
            b'\nnamespace Mukanov.Bosonic\ndef unauditedV31 := 1\nend Mukanov.Bosonic\n')
        for key in PENDING:
            rejects('paper/REVIEW_V31_ACCEPTANCE.json', lambda b,k=key:
                b.replace(('"'+k+'": false').encode(), ('"'+k+'": true').encode()))
        rejects('scripts/prepare_release_audit.py', lambda b:b.replace(
            b'"AxiomAuditV31.lean"', b'"missing_new_audit.lean"'))
        rejects('scripts/check_axioms.py', lambda b:b.replace(
            b'from v31_audit import validate_sources, validate_combined',
            b'from v30_audit import validate_sources, validate_combined'))
        print(f'v31 scope/preservation guard tests OK: {count}')

if __name__ == '__main__':
    main()

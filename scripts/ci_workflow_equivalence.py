#!/usr/bin/env python3
"""A strictly additive, opt-in disk-safe copy of the protected Lean workflow."""
from pathlib import Path
import hashlib
ORIGINAL_WORKFLOW_SHA='4504765667d05221065a910b9665cc4f8f08f67894948fcd0b69e33f9bf6e927'
LABEL='lean-disk-safe'

def render(original: str) -> str:
    if hashlib.sha256(original.encode()).hexdigest()!=ORIGINAL_WORKFLOW_SHA:
        raise ValueError('The protected original workflow has changed')
    start=original.index('on:\n')
    end=original.index('permissions:',start)
    result=original[:start]+"on:\n  pull_request:\n    types: [labeled]\n\n"+original[end:]
    result=result.replace('name: Lean verification\n','name: Lean verification (disk-safe)\n',1)
    result=result.replace('  build:\n    runs-on:',
        "  build:\n    if: github.event.label.name == 'lean-disk-safe' && github.event.pull_request.head.repo.full_name == github.repository\n    runs-on:",1)
    marker='      - name: Reject proof escapes\n'
    prep="""      - name: Prepare disposable runner disk
        run: python3 scripts/ci_runner_disk.py --execute --min-free-gib 28

      - name: Verify additive workflow and exact source contract
        run: python3 scripts/check_v45_contracts.py

"""
    if marker not in result:raise ValueError('Original proof preflight missing')
    result=result.replace(marker,prep+marker,1)
    result+="""
      - name: Preserve disposable runner disk report
        if: always()
        uses: actions/upload-artifact@v4
        with:
          name: lean-runner-space-${{ github.event.pull_request.head.sha }}
          path: ${{ runner.temp }}/lean-disk-preparation.json
          if-no-files-found: ignore
          retention-days: 7
"""
    return result

def check(root: Path) -> dict:
    old=root/'.github/workflows/lean.yml'
    new=root/'.github/workflows/lean-disk-safe.yml'
    expected=render(old.read_text())
    if not new.is_file() or new.is_symlink() or new.read_text()!=expected:
        raise ValueError('The additive workflow no longer preserves every original verification step')
    return {'original_workflow_byte_preserved':True,'original_checks_preserved':True,
            'trigger':'pull_request.labeled','activation_label':LABEL,
            'automatic_push_runs':False,'permission_scope':'contents: read',
            'runner_cleanup_before_dependencies':True}
if __name__=='__main__':
    import json
    print(json.dumps(check(Path.cwd()),indent=2))

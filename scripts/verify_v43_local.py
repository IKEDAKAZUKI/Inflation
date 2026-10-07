#!/usr/bin/env python3
"""Immutable complete local verification of the v43 candidate.
Every new module is freshly recompiled. Existing dependencies and old project
artifacts may be reused, with their pinned sources checked before and after.
"""
from __future__ import annotations
import argparse, datetime as dt, hashlib, json, os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from audit_common import imports
from pathlib import Path
from checked_lean import stop_group
from verify_release import source_inventory as old_source_inventory
from verify_v36_local import dependencies
from v43_guard_suites import suite_args

COUNTS=[1971,106,103,102,103,55,41,199,90,103,233,412,102,276,351]

def digest(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()

def source_inventory() -> dict[str,str]:
    values=old_source_inventory()
    for name in ['AxiomAuditV37.lean','AxiomAuditV38.lean','AxiomAuditV39.lean','AxiomAuditV40.lean','AxiomAuditV41.lean','AxiomAuditV42.lean','AxiomAuditV43.lean']:
        values[name]=digest(Path(name))
    return dict(sorted(values.items()))

def main() -> int:
    ap=argparse.ArgumentParser()
    ap.add_argument('--output',type=Path,required=True)
    args=ap.parse_args()
    root=Path.cwd().resolve()
    out=args.output.resolve()
    if out.exists():
        ap.error('Output must be a new directory. Preserve earlier successful and failed receipts.')
    out.mkdir(parents=True)
    before=source_inventory()
    base=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
    dep_before=dependencies(root)
    env=os.environ.copy()
    env['LEAN_PATH']=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],text=True).strip()
    lean=subprocess.check_output(['lake','env','which','lean'],text=True).strip()
    version=subprocess.check_output([lean,'--version'],env=env,text=True).strip()
    if '4.33.1' not in version:
        raise ValueError('Unexpected compiler version')
    tasks=[]
    modules=json.loads((root/'paper/REVIEW_V43_MODULES.json').read_text())
    if len(modules)!=29 or len(set(modules))!=29:
        raise ValueError('Expected all 29 new modules')
    for source in modules:
        name=Path(source).stem
        tasks.append(('fresh_'+name,[sys.executable,'scripts/checked_lean.py','--lean',lean,
            '--root',str(root),'--source',source,
            '--output',str(root/'.lake/build/lib/lean'/Path(source).with_suffix('.olean')),
            '--log',str(out/(name+'.lean.log')),'--receipt',str(out/(name+'.json')),
            '--timeout','600'],630))
    for name in ['check_imports','check_v43_proof_escapes','check_source_versions',
                 'check_coverage','check_claims','check_v43_contracts']:
        tasks.append((name,[sys.executable,'scripts/'+name+'.py'],300))
    tasks.extend([
        ('full_build',['lake','build'],1800),
        ('all_guard_suites',[sys.executable,'scripts/guard_report.py','--root',str(root),
            '--output',str(out/'guards'),*suite_args(root)],1200),
        ('prepare_audit',[sys.executable,'scripts/prepare_release_audit.py'],1200),
        ('all_target_lean_audit',[lean,'GeneratedReleaseAudit.lean'],900),
        ('all_target_validator',[sys.executable,'scripts/check_axioms.py',
            str(out/'all_target_lean_audit.log')],300)
    ])
    def run_task(task):
        name,command,timeout=task
        print('START',name,flush=True)
        started=time.monotonic()
        log=out/(name+'.log')
        timed=False
        code=125
        error=None
        with log.open('xb') as stream:
            try:
                proc=subprocess.Popen(command,cwd=root,env=env,stdout=stream,
                    stderr=subprocess.STDOUT,start_new_session=True)
                try:
                    rc=proc.wait(timeout=timeout)
                    code=rc if rc>=0 else 128-rc
                except subprocess.TimeoutExpired:
                    stop_group(proc)
                    code=124
                    timed=True
            except OSError as exc:
                error=str(exc)
                stream.write((error+'\n').encode())
        record={'name':name,'command':command,'exit_code':code,'timed_out':timed,
            'elapsed_seconds':round(time.monotonic()-started,3),'log':log.name,
            'log_sha256':digest(log),'launch_error':error}
        print('END',json.dumps(record),flush=True)
        return record

    records=[]
    failed=False
    fresh_tasks={n:tasks[i] for i,n in enumerate(modules)}
    bymodule={n[:-5].replace('/','.'):n for n in modules}
    dependencies_new={n:{bymodule[k] for k in imports(root/n) if k in bymodule} for n in modules}
    pending=set(modules)
    completed={}
    # Each independent compiler uses its own immutable receipt and -j 1.
    # An importer is scheduled only after all of its new imported modules pass.
    with ThreadPoolExecutor(max_workers=3) as pool:
        running={}
        while pending or running:
            if not failed:
                ready=[n for n in modules if n in pending and dependencies_new[n]<=set(completed)]
                for n in ready[:3-len(running)]:
                    pending.remove(n)
                    running[pool.submit(run_task,fresh_tasks[n])]=n
            if not running:
                if pending and not failed:raise ValueError('Unresolved new-module dependency cycle')
                break
            done,_=wait(running,return_when=FIRST_COMPLETED)
            for f in done:
                n=running.pop(f);record=f.result();completed[n]=record
                if record['exit_code']:
                    failed=True
                    print((out/record['log']).read_text()[-16000:],flush=True)
        records.extend(completed[n] for n in modules if n in completed)
    if not failed:
        for task in tasks[len(modules):]:
            record=run_task(task);records.append(record)
            if record['exit_code']:
                failed=True
                print((out/record['log']).read_text()[-16000:],flush=True)
                break
    after=source_inventory()
    try:
        dep_after=dependencies(root)
    except Exception as exc:
        dep_after={'error':str(exc)}
        failed=True
    if before!=after or dep_before!=dep_after:
        failed=True
    guard_path=out/'guards/SUMMARY.json'
    guards=json.loads(guard_path.read_text()) if guard_path.exists() else None
    success=not failed and len(records)==len(tasks)
    receipt={
        'schema_version':1,'verified_at_utc':dt.datetime.now(dt.timezone.utc).isoformat(),
        'base_commit':base,'lean_toolchain':(root/'lean-toolchain').read_text().strip(),
        'lean_version':version,'dependencies_before':dep_before,'dependencies_after':dep_after,
        'source_inputs':before,'source_unchanged':before==after,
        'source_inventory_sha256':hashlib.sha256(json.dumps(before,sort_keys=True,separators=(',',':')).encode()).hexdigest(),
        'checks':records,'passed':success,'exit_code':0 if success else 1,
        'expected_stages':len(tasks),'new_modules':len(modules),'fresh_compilation_scheduler':{'workers':3,'dependency_order_enforced':True,'compiler_threads_each':1},
        'fresh_new_modules':sum(
            x['name'].startswith('fresh_') and x['exit_code']==0 for x in records),
        'guard_summary':({'suites':guards['completed_suites'],'executions':guards['total_executions'],
            'passed':guards['passed']} if guards else None),
        'full_build_performed':any(x['name']=='full_build' and x['exit_code']==0 for x in records),
        'audit_counts':COUNTS,'audit_targets_are_selected_milestones':True,
        'full_paper_complete':False,'publication_performed_at_verification_time':False,
        'hosted_ci_requested_at_verification_time':False,
        'scope':'original_Sp4_actual_Williamson_log_negativity_purity_and_MS_Hilbert_references',
        'axiom_audit_is_independent_alternative_kernel_replay':False
    }
    result=out/'RESULT.json'
    result.write_text(json.dumps(receipt,indent=2)+'\n')
    print('V43_FINAL_RESULT',json.dumps({'passed':success,'receipt':str(result),
        'receipt_sha256':digest(result),'sources':len(before),'stages':len(records),
        'guard_summary':receipt['guard_summary']}),flush=True)
    return receipt['exit_code']

if __name__=='__main__':
    raise SystemExit(main())

#!/usr/bin/env python3
"""Reproduce the complete v36 verification without replacing earlier receipts."""
from __future__ import annotations
import argparse,datetime as dt,hashlib,json,os,subprocess,sys,time
from pathlib import Path
from checked_lean import stop_group
from verify_release import source_inventory

def digest(path:Path)->str:return hashlib.sha256(path.read_bytes()).hexdigest()
def dependencies(root:Path)->list[dict]:
    result=[]
    for p in json.loads((root/'lake-manifest.json').read_text())['packages']:
        directory=root/'.lake/packages'/p['name']
        head=subprocess.check_output(['git','rev-parse','HEAD'],cwd=directory,text=True).strip()
        status=subprocess.check_output(['git','status','--porcelain','--untracked-files=no'],cwd=directory,text=True)
        record={'name':p['name'],'pinned_revision':p['rev'],'actual_head':head,'tracked_clean':not status.strip()}
        if head!=p['rev'] or status.strip():raise ValueError('Dependency revision or tracked source changed: '+p['name'])
        result.append(record)
    return result

def main()->int:
    ap=argparse.ArgumentParser();ap.add_argument('--output',type=Path,required=True);args=ap.parse_args()
    root=Path.cwd().resolve();out=args.output.resolve()
    if out.exists():ap.error('Output must be new to preserve previous evidence')
    out.mkdir(parents=True)
    before=source_inventory();base=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
    dep_before=dependencies(root)
    raw_env=subprocess.check_output(['lake','env',sys.executable,'-c','import os,json;print(json.dumps(dict(os.environ)))'],text=True)
    env=json.loads(raw_env)
    lean=subprocess.check_output(['lake','env','which','lean'],text=True).strip()
    version=subprocess.check_output([lean,'--version'],env=env,text=True).strip()
    if '4.33.1' not in version:raise ValueError('Unexpected Lean toolchain')
    tasks=[]
    for src in json.loads((root/'paper/REVIEW_V36_MODULES.json').read_text()):
        name=Path(src).stem
        tasks.append(('fresh_'+name,[sys.executable,'scripts/checked_lean.py','--lean',lean,
            '--root',str(root),'--source',src,'--output',str(root/'.lake/build/lib/lean'/Path(src).with_suffix('.olean')),
            '--log',str(out/(name+'.lean.log')),'--receipt',str(out/(name+'.json')),'--timeout','300'],330))
    for name in ['check_imports','check_proof_escapes','check_source_versions','check_coverage','check_claims','check_v36_contracts']:
        tasks.append((name,[sys.executable,'scripts/'+name+'.py'],300))
    tasks.extend([
      ('full_build',['lake','build'],1800),
      ('all_guard_suites',[sys.executable,'scripts/guard_report.py','--root',str(root),'--output',str(out/'guards')],900),
      ('prepare_audit',[sys.executable,'scripts/prepare_release_audit.py'],900),
      ('all_target_lean_audit',[lean,'GeneratedReleaseAudit.lean'],600),
      ('all_target_validator',[sys.executable,'scripts/check_axioms.py',str(out/'all_target_lean_audit.log')],300)])
    records=[];failed=False
    for name,command,timeout in tasks:
        print('START',name,flush=True);start=time.monotonic();log=out/(name+'.log');timed=False;code=125
        with log.open('xb') as stream:
            proc=subprocess.Popen(command,cwd=root,env=env,stdout=stream,stderr=subprocess.STDOUT,start_new_session=True)
            try:rc=proc.wait(timeout=timeout);code=rc if rc>=0 else 128-rc
            except subprocess.TimeoutExpired:stop_group(proc);code=124;timed=True
        record={'name':name,'command':command,'exit_code':code,'timed_out':timed,
          'elapsed_seconds':round(time.monotonic()-start,3),'log':log.name,'log_sha256':digest(log)}
        records.append(record);print('END',json.dumps(record),flush=True)
        if code:
            print(log.read_text()[-18000:],flush=True);failed=True;break
    after=source_inventory()
    try:dep_after=dependencies(root)
    except Exception as exc:dep_after={'error':str(exc)};failed=True
    if before!=after or dep_before!=dep_after:failed=True
    guards=json.loads((out/'guards/SUMMARY.json').read_text()) if (out/'guards/SUMMARY.json').exists() else None
    receipt={'schema_version':1,'verified_at_utc':dt.datetime.now(dt.timezone.utc).isoformat(),
      'base_commit':base,'lean_toolchain':(root/'lean-toolchain').read_text().strip(),'lean_version':version,
      'dependencies_before':dep_before,'dependencies_after':dep_after,'source_inputs':before,
      'source_unchanged':before==after,'source_inventory_sha256':hashlib.sha256(json.dumps(before,sort_keys=True,separators=(',',':')).encode()).hexdigest(),
      'checks':records,'passed':not failed and len(records)==len(tasks),'exit_code':1 if failed else 0,
      'guard_summary':({'suites':guards['completed_suites'],'executions':guards['total_executions'],'passed':guards['passed']} if guards else None),
      'full_build_performed':any(x['name']=='full_build' and x['exit_code']==0 for x in records),
      'audit_counts':[1971,106,103,102,103,55,41,199],'full_paper_complete':False,
      'publication_performed_at_verification_time':False,'hosted_ci_requested_at_verification_time':False,
      'scope':'same_reduced_output_moments_and_actual_amplifier'}
    (out/'RESULT.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print('V36_FINAL_RESULT',json.dumps({'passed':receipt['passed'],'receipt':str(out/'RESULT.json'),
      'receipt_sha256':digest(out/'RESULT.json'),'sources':len(before),'guard_summary':receipt['guard_summary']}),flush=True)
    return 0 if receipt['passed'] else 1
if __name__=='__main__':raise SystemExit(main())

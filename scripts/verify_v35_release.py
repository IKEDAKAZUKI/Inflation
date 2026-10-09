#!/usr/bin/env python3
"""Recompile new proofs, build the rooted project, and audit every generation.

Each run uses a fresh evidence directory. Child exit codes and timeouts are
recorded and propagated. Older immutable receipts remain unchanged.
"""
from pathlib import Path
import argparse,datetime,hashlib,json,os,shutil,subprocess,sys,time
from verify_release import source_inventory
from check_v35_contracts import check, MODULES


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def dependency_records(root):
    result=[]
    for pkg in json.loads((root/'lake-manifest.json').read_text())['packages']:
        p=root/'.lake/packages'/pkg['name']
        head=subprocess.check_output(['git','rev-parse','HEAD'],cwd=p,text=True).strip()
        status=subprocess.check_output(['git','status','--porcelain','--untracked-files=no'],cwd=p,text=True)
        if head!=pkg['rev'] or status:
            raise ValueError('Pinned dependency changed: '+pkg['name'])
        result.append({'name':pkg['name'],'head':head,'tracked_clean':not status})
    return result


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--output',type=Path,required=True)
    args=ap.parse_args()
    root=Path.cwd().resolve()
    out=args.output.resolve();out.mkdir(parents=True,exist_ok=False)
    before=source_inventory();checks=[];failed=0;deps=[]
    start=datetime.datetime.now(datetime.timezone.utc).isoformat()
    try:
        scope=check(root)
        deps=dependency_records(root)
        lean=shutil.which('lean')
        if not lean: raise ValueError('Lean missing from the lake environment')
        version=subprocess.check_output([lean,'--version'],text=True).strip()
        if not version.startswith('Lean (version 4.33.1,'):
            raise ValueError('Unexpected compiler: '+version)
        tasks=[]
        for source in MODULES:
            name=Path(source).stem
            tasks.append(('fresh_'+name,[sys.executable,'scripts/checked_lean.py',
                '--lean',lean,'--root',str(root),'--source',source,
                '--output',str(root/'.lake/build/lib/lean'/Path(source).with_suffix('.olean')),
                '--log',str(out/(name+'.lean.log')),'--receipt',str(out/(name+'.json')),
                '--timeout','300'],330))
        for name in ['check_imports','check_proof_escapes','check_source_versions',
                     'check_coverage','check_claims','check_v35_contracts']:
            tasks.append((name,[sys.executable,'scripts/'+name+'.py'],300))
        tasks += [
          ('full_build',['lake','build'],1800),
          ('all_guard_suites',[sys.executable,'scripts/guard_report.py','--root',str(root),'--output',str(out/'guards')],600),
          ('prepare_audit',[sys.executable,'scripts/prepare_release_audit.py'],600),
          ('all_target_lean_audit',[lean,'GeneratedReleaseAudit.lean'],900),
          ('all_target_validator',[sys.executable,'scripts/check_axioms.py',str(out/'all_target_lean_audit.log')],300)]
        for name,cmd,limit in tasks:
            print('START',name,flush=True);t=time.monotonic();timeout=False
            with (out/(name+'.log')).open('x') as f:
                proc=subprocess.Popen(cmd,cwd=root,stdout=f,stderr=subprocess.STDOUT,start_new_session=True)
                try: code=proc.wait(timeout=limit)
                except subprocess.TimeoutExpired:
                    import signal
                    timeout=True;os.killpg(proc.pid,signal.SIGKILL);proc.wait();code=124
            result={'name':name,'command':cmd,'exit_code':code,'timed_out':timeout,
                    'elapsed_seconds':round(time.monotonic()-t,3),
                    'log_sha256':digest(out/(name+'.log'))}
            checks.append(result)
            print('END',json.dumps(result),flush=True)
            if code:
                failed=code if code>0 else 128-code
                print((out/(name+'.log')).read_text()[-16000:],flush=True)
                break
        if dependency_records(root)!=deps: raise ValueError('Dependencies changed during verification')
    except Exception as exc:
        failed=failed or 125
        (out/'driver-error.txt').write_text(repr(exc)+'\n')
        print('FAILED',repr(exc),flush=True)
    after=source_inventory()
    if after!=before: failed=failed or 125
    record={'schema_version':1,'started_at_utc':start,
      'ended_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
      'base_commit':subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip(),
      'source_inputs':before,'source_unchanged':before==after,'dependency_revisions':deps,
      'checks':checks,'passed':failed==0,'exit_code':failed,
      'push_performed_at_local_verification':False,'hosted_ci_requested_at_local_verification':False,
      'full_paper_complete':False,
      'scope':'Given-unitary Weyl laws imply original common-domain graph transport and mixed-state moments.'}
    gp=out/'guards/SUMMARY.json'
    if gp.exists(): record['guard_summary']=json.loads(gp.read_text())
    record['evidence_files']={str(p.relative_to(out)):digest(p) for p in sorted(out.rglob('*')) if p.is_file()}
    (out/'RESULT.json').write_text(json.dumps(record,indent=2)+'\n')
    print('V35_FINAL_RESULT',json.dumps({'passed':record['passed'],'exit_code':failed,'receipt':str(out/'RESULT.json'),'receipt_sha256':digest(out/'RESULT.json')}),flush=True)
    return failed

if __name__=='__main__':raise SystemExit(main())

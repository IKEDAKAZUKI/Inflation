#!/usr/bin/env python3
"""Immutable exact-source release verification, reusing the completed current
618-cell kernel computation only after checking its entire source dependency
closure and object fingerprints. The whole project, guards and audit run anew.
"""
from pathlib import Path
import argparse,datetime as dt,hashlib,json,os,re,subprocess,sys,time
from checked_lean import stop_group
from verify_v45_local import source_inventory as previous_inventory
from verify_v36_local import dependencies

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def source_inventory():
    d=previous_inventory()
    d.update({str(p):sha(p) for p in Path('paper/certificates/v46').rglob('*') if p.is_file()})
    return dict(sorted(d.items()))

def verify_cells(root):
    rp=root/'verification/review-v46-current-cell-build-r1/RESULT.json'
    d=json.loads(rp.read_text())
    if not (d['passed'] and d['exit_code']==0 and d['source_unchanged'] and d['cells']==618):raise ValueError('Complete current-cell verification missing')
    if len(d['batches'])!=20 or sha(rp.parent/'build.log')!=d['log_sha256']:raise ValueError('Current-cell build log changed')
    for module,h in d['source_inputs'].items():
        p=root/(module.replace('.','/')+'.lean')
        if not p.is_file() or sha(p)!=h:raise ValueError('Verified cell transitive source changed: '+module)
    for b in d['batches']:
        p=root/('.lake/build/lib/lean/'+b['module'].replace('.','/')+'.olean')
        if not b['built_record_present'] or not p.is_file() or sha(p)!=b['artifact_sha256']:raise ValueError('Verified batch artifact changed: '+b['module'])
    return {'receipt':str(rp.relative_to(root)),'receipt_sha256':sha(rp),'cells':618,'batches':20,
        'transitive_source_count':len(d['source_inputs']),'all_transitive_sources_unchanged':True,
        'all_batch_artifacts_match_fresh_compilation':True,'kernel_arithmetic':'decide +kernel'}

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--output',type=Path,required=True);args=ap.parse_args()
    root=Path.cwd().resolve();out=args.output.resolve()
    if out.exists():raise ValueError('Use a new immutable verification directory')
    from check_v46_contracts import check
    from v46_guard_suites import suite_args
    from v46_audit import validate_sources
    check(root);cells=verify_cells(root)
    out.mkdir(parents=True)
    before=source_inventory();dbefore=dependencies(root);start=dt.datetime.now(dt.timezone.utc).isoformat()
    modules=json.loads((root/'paper/REVIEW_V46_MODULES.json').read_text());counts=list(map(len,validate_sources(root)))
    records=[];failed=False
    def run(name,cmd,timeout):
        nonlocal failed
        p=out/(name+'.log');t=time.monotonic();timed=False;error=None
        print('START',name,flush=True)
        with p.open('xb') as stream:
            try:
                child=subprocess.Popen(cmd,cwd=root,stdout=stream,stderr=subprocess.STDOUT,start_new_session=True)
                try:rc=child.wait(timeout=timeout);rc=rc if rc>=0 else 128-rc
                except subprocess.TimeoutExpired:stop_group(child);rc=124;timed=True
            except OSError as exc:error=str(exc);stream.write((error+'\n').encode());rc=125
        item={'name':name,'command':cmd,'exit_code':rc,'timed_out':timed,'elapsed_seconds':round(time.monotonic()-t,3),
            'log':p.name,'log_sha256':sha(p),'launch_error':error}
        records.append(item);failed=failed or rc!=0
        print('END',json.dumps(item),flush=True)
        if rc:print(p.read_text()[-18000:],flush=True)
    tasks=[(n,[sys.executable,'scripts/'+n+'.py'],600) for n in
        ['check_imports','check_v46_proof_escapes','check_source_versions','check_coverage','check_claims','check_v46_contracts']]
    tasks += [('complete_current_build',['lake','build'],5400),
        ('all_guard_suites',[sys.executable,'scripts/guard_report.py','--root',str(root),'--output',str(out/'guards'),*suite_args(root)],1800),
        ('prepare_audit',[sys.executable,'scripts/prepare_release_audit.py'],1800),
        ('all_target_lean_audit',['lake','env','lean','GeneratedReleaseAudit.lean'],1200),
        ('all_target_validator',[sys.executable,'scripts/check_axioms.py',str(out/'all_target_lean_audit.log')],300)]
    for task in tasks:
        run(*task)
        if failed:break
    evidence=[]
    for source in modules:
        obj=root/('.lake/build/lib/lean/'+source[:-5]+'.olean')
        trace=obj.with_suffix('.trace')
        evidence.append({'source':source,'source_sha256':sha(root/source),'artifact':str(obj.relative_to(root)),
            'artifact_sha256':sha(obj) if obj.is_file() else None,'lake_trace_sha256':sha(trace) if trace.is_file() else None})
    after=source_inventory();dafter=dependencies(root)
    g=None
    if (out/'guards/SUMMARY.json').exists():
        raw=json.loads((out/'guards/SUMMARY.json').read_text());g={'passed':raw['passed'],'suites':raw['completed_suites'],'executions':raw['total_executions']}
    cell_after=verify_cells(root)
    passed=bool(not failed and len(records)==11 and before==after and dbefore==dafter and cells==cell_after
        and all(x['artifact_sha256'] for x in evidence) and g and g['passed'] and g['suites']==61)
    result={'version':'v46','started_at_utc':start,'finished_at_utc':dt.datetime.now(dt.timezone.utc).isoformat(),
        'base_commit':subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip(),
        'lean_version':subprocess.check_output(['lake','env','lean','--version'],text=True).strip(),
        'source_inputs':before,'source_inventory_sha256':hashlib.sha256(json.dumps(before,sort_keys=True).encode()).hexdigest(),
        'source_unchanged':before==after,'dependencies_before':dbefore,'dependencies_after':dafter,
        'checks':records,'expected_stages':11,'new_modules':len(modules),'module_evidence':evidence,
        'completed_current_cell_verification':cells,'current_cell_verification_after':cell_after,
        'guard_summary':g,'audit_counts':counts,'full_build_performed':any(c['name']=='complete_current_build' and c['exit_code']==0 for c in records),
        'earlier_dependency_artifacts_reused':True,'all_new_modules_fresh_in_this_single_invocation':False,
        'alternative_kernel_replay_claimed':False,'full_paper_complete':False,
        'publication_performed_at_verification_time':False,'hosted_ci_requested_at_verification_time':False,
        'passed':passed,'exit_code':0 if passed else 1}
    (out/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n')
    print('V46_FINAL_RESULT',json.dumps({k:result[k] for k in ['passed','new_modules','guard_summary','audit_counts','source_unchanged']}),flush=True)
    return result['exit_code']
if __name__=='__main__':raise SystemExit(main())

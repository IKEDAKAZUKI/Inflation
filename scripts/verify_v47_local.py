#!/usr/bin/env python3
"""Immutable whole-project validation with exact-source reused kernel certificates.
The old ODE cells and new observation windows have separate fresh compilation
receipts. Every final source, dependency, guard suite and audit target is checked.
"""
from pathlib import Path
import argparse,datetime as dt,hashlib,json,os,subprocess,sys,time
from checked_lean import stop_group
from verify_v46_local import source_inventory as previous_inventory,verify_cells
from verify_v36_local import dependencies
from audit_common import imports

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def source_inventory():
    d=previous_inventory()
    for folder in ['paper/certificates/v47','paper/revisions']:
        d.update({str(p):sha(p) for p in Path(folder).rglob('*') if p.is_file()})
    return dict(sorted(d.items()))

def verify_windows(root):
    rp=root/'verification/review-v47-integer-window-build-r1/RESULT.json'
    d=json.loads(rp.read_text())
    if not (d['passed'] and d['exit_code']==0 and d['source_unchanged'] and d['windows']==149):
        raise ValueError('Completed exact-source observation proof is absent')
    if len(d['batches'])!=25 or sha(rp.parent/'build.log')!=d['log_sha256']:
        raise ValueError('Observation build log or complete module inventory changed')
    actual={}
    def visit(m):
        if m in actual:return
        p=root/(m.replace('.','/')+'.lean')
        if not p.is_file():raise ValueError('Missing transitive Lean source: '+m)
        actual[m]=sha(p)
        for dep in imports(p):
            if dep=='Mukanov' or dep.startswith('Mukanov.'):visit(dep)
    for b in d['batches']:visit(b['module'])
    if actual!=d['source_inputs']:raise ValueError('Observation proof dependency closure changed')
    for b in d['batches']:
        p=root/b['artifact']
        if not b['built_record_present'] or sha(root/b['source'])!=b['sha256'] or not p.is_file() or sha(p)!=b['artifact_sha256']:
            raise ValueError('Freshly checked observation artifact changed: '+b['module'])
    deps=dependencies(root)
    if deps!=d['dependencies_before'] or deps!=d['dependencies_after']:raise ValueError('Pinned observation dependencies changed')
    return {'receipt':str(rp.relative_to(root)),'receipt_sha256':sha(rp),'windows':149,'batches':25,
        'transitive_source_count':len(actual),'all_transitive_sources_unchanged':True,
        'all_batch_artifacts_match_fresh_compilation':True,'kernel_arithmetic':'decide +kernel'}

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--output',type=Path,required=True);args=ap.parse_args()
    root=Path.cwd().resolve();out=args.output.resolve()
    if out.exists():raise ValueError('Use a new immutable evidence directory')
    from check_v47_contracts import check
    from v47_guard_suites import suite_args
    from v47_audit import validate_sources
    check(root);ode=verify_cells(root);windows=verify_windows(root)
    before=source_inventory();dbefore=dependencies(root);out.mkdir(parents=True)
    started=dt.datetime.now(dt.timezone.utc).isoformat();t0=time.monotonic()
    modules=json.loads((root/'paper/REVIEW_V47_MODULES.json').read_text());counts=list(map(len,validate_sources(root)))
    records=[];failed=False
    def run(name,cmd,timeout):
        nonlocal failed
        path=out/(name+'.log');start=time.monotonic();timed=False;error=None
        print('START',name,flush=True)
        with path.open('xb') as f:
            try:
                child=subprocess.Popen(cmd,cwd=root,stdout=f,stderr=subprocess.STDOUT,start_new_session=True)
                try:rc=child.wait(timeout=timeout);rc=rc if rc>=0 else 128-rc
                except subprocess.TimeoutExpired:stop_group(child);rc=124;timed=True
            except OSError as exc:error=str(exc);f.write((error+'\n').encode());rc=125
        item={'name':name,'command':cmd,'exit_code':rc,'timed_out':timed,'elapsed_seconds':round(time.monotonic()-start,3),
            'log':path.name,'log_sha256':sha(path),'launch_error':error}
        records.append(item);failed=failed or rc!=0
        print('END',json.dumps(item),flush=True)
        if rc:print(path.read_text()[-18000:],flush=True)
    tasks=[(n,[sys.executable,'scripts/'+n+'.py'],600) for n in
        ['check_imports','check_v47_proof_escapes','check_source_versions','check_coverage','check_claims',
         'check_v47_contracts','check_v47_manuscript','integer_observation_data']]
    tasks += [('complete_current_build',['lake','build'],5400),
        ('all_guard_suites',[sys.executable,'scripts/guard_report.py','--root',str(root),'--output',str(out/'guards'),*suite_args(root)],1800),
        ('prepare_audit',[sys.executable,'scripts/prepare_release_audit.py'],1800),
        ('all_target_lean_audit',['lake','env','lean','GeneratedReleaseAudit.lean'],1200),
        ('all_target_validator',[sys.executable,'scripts/check_axioms.py',str(out/'all_target_lean_audit.log')],300)]
    for task in tasks:
        run(*task)
        if failed:break
    evidence=[]
    for n in modules:
        obj=root/('.lake/build/lib/lean/'+n[:-5]+'.olean')
        evidence.append({'source':n,'source_sha256':sha(root/n),'artifact':str(obj.relative_to(root)),
            'artifact_sha256':sha(obj) if obj.is_file() else None})
    after=source_inventory();dafter=dependencies(root)
    g=None
    if (out/'guards/SUMMARY.json').exists():
        raw=json.loads((out/'guards/SUMMARY.json').read_text());g={'passed':raw['passed'],'suites':raw['completed_suites'],'executions':raw['total_executions']}
    ode_after=verify_cells(root);windows_after=verify_windows(root)
    passed=bool(not failed and len(records)==13 and before==after and dbefore==dafter and ode==ode_after and windows==windows_after
        and all(x['artifact_sha256'] for x in evidence) and g and g['passed'] and g['suites']==65)
    result={'version':'v47','started_at_utc':started,'finished_at_utc':dt.datetime.now(dt.timezone.utc).isoformat(),
        'elapsed_seconds':round(time.monotonic()-t0,3),
        'base_commit':subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip(),
        'lean_version':subprocess.check_output(['lake','env','lean','--version'],text=True).strip(),
        'source_inputs':before,'source_inventory_sha256':hashlib.sha256(json.dumps(before,sort_keys=True).encode()).hexdigest(),
        'source_unchanged':before==after,'dependencies_before':dbefore,'dependencies_after':dafter,
        'checks':records,'expected_stages':13,'new_modules':len(modules),'module_evidence':evidence,
        'old_ODE_cell_verification':ode,'old_ODE_cell_verification_after':ode_after,
        'new_observation_window_verification':windows,'new_observation_window_verification_after':windows_after,
        'guard_summary':g,'audit_counts':counts,'full_build_performed':any(c['name']=='complete_current_build' and c['exit_code']==0 for c in records),
        'earlier_dependency_artifacts_reused':True,'all_new_modules_fresh_in_this_single_invocation':False,
        'alternative_kernel_replay_claimed':False,'full_paper_complete':False,
        'publication_performed_at_verification_time':False,'hosted_ci_requested_at_verification_time':False,
        'matching_head_hosted_success_claimed':False,'passed':passed,'exit_code':0 if passed else 1}
    (out/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n')
    print('V47_FINAL_RESULT',json.dumps({k:result[k] for k in ['passed','new_modules','guard_summary','audit_counts','source_unchanged']}),flush=True)
    return result['exit_code']
if __name__=='__main__':raise SystemExit(main())

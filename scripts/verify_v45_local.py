#!/usr/bin/env python3
"""Immutable verification of the exact v45 source, with all new modules rebuilt.
Only generated objects of the new modules are cleared. Pinned dependencies and
historical proof sources are checked before and after the complete verification.
"""
from pathlib import Path
import argparse,datetime as dt,hashlib,json,os,re,subprocess,sys,time
from checked_lean import stop_group
from verify_release import source_inventory as earlier_inventory
from verify_v36_local import dependencies

def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def source_inventory():
    result=earlier_inventory()
    result.update({str(p):sha(p) for p in Path('.').glob('AxiomAuditV*.lean')})
    return dict(sorted(result.items()))

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--output',type=Path,required=True)
    args=ap.parse_args()
    root=Path.cwd().resolve()
    out=args.output.resolve()
    if out.exists():raise ValueError('Use a new immutable evidence directory')
    from check_v45_contracts import check
    from v45_guard_suites import suite_args
    from v45_audit import validate_sources
    check(root)
    out.mkdir(parents=True)
    before=source_inventory()
    dep_before=dependencies(root)
    modules=json.loads((root/'paper/REVIEW_V45_MODULES.json').read_text())
    fixed=validate_sources(root)
    base=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip()
    lean=subprocess.check_output(['lake','env','which','lean'],text=True).strip()
    version=subprocess.check_output([lean,'--version'],text=True).strip()
    if '4.33.1' not in version:raise ValueError('Pinned Lean version mismatch')
    records=[]
    fresh=[]
    failed=False
    started=dt.datetime.now(dt.timezone.utc).isoformat()
    def run(name,command,timeout):
        nonlocal failed
        log=out/(name+'.log')
        t=time.monotonic()
        timed=False
        error=None
        print('START',name,flush=True)
        with log.open('xb') as stream:
            try:
                proc=subprocess.Popen(command,cwd=root,stdout=stream,stderr=subprocess.STDOUT,start_new_session=True)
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
                code=125
        record={'name':name,'command':command,'exit_code':code,'timed_out':timed,
            'elapsed_seconds':round(time.monotonic()-t,3),'log':log.name,
            'log_sha256':sha(log),'launch_error':error}
        records.append(record)
        failed=failed or code!=0
        print('END',json.dumps(record),flush=True)
        if code:print(log.read_text()[-20000:],flush=True)
        return record
    for name in ['check_imports','check_v45_proof_escapes','check_source_versions',
        'check_coverage','check_claims','check_v45_contracts']:
        run(name,[sys.executable,'scripts/'+name+'.py'],600)
        if failed:break
    if not failed:
        for source in modules:
            if not source.startswith('Mukanov/') or not source.endswith('.lean') or '..' in Path(source).parts:
                raise ValueError('Invalid new source path')
            artifact=root/'.lake/build/lib/lean'/Path(source).with_suffix('.olean')
            prior=sha(artifact) if artifact.is_file() else None
            if artifact.exists():artifact.unlink()
            fresh.append({'source':source,'source_sha256_before':sha(root/source),
                'artifact':str(artifact.relative_to(root)),'previous_artifact_sha256':prior,
                'artifact_absent_before_build':not artifact.exists()})
        run('fresh_complete_build',['lake','build'],1800)
        buildlog=(out/'fresh_complete_build.log').read_text()
        for item in fresh:
            artifact=root/item['artifact']
            item['source_sha256_after']=sha(root/item['source'])
            item['artifact_sha256_after']=sha(artifact) if artifact.is_file() else None
            module=item['source'][:-5].replace('/','.')
            item['built_record_present']=bool(re.search(r'Built '+re.escape(module)+r'(?:\s|$)',buildlog))
            item['passed']=bool(not failed and item['artifact_absent_before_build'] and artifact.is_file()
                and artifact.stat().st_size and item['source_sha256_before']==item['source_sha256_after']
                and item['built_record_present'])
        if not all(item['passed'] for item in fresh):failed=True
    tasks=[('all_guard_suites',[sys.executable,'scripts/guard_report.py','--root',str(root),
        '--output',str(out/'guards'),*suite_args(root)],1200),
        ('prepare_audit',[sys.executable,'scripts/prepare_release_audit.py'],1200),
        ('all_target_lean_audit',['lake','env','lean','GeneratedReleaseAudit.lean'],900),
        ('all_target_validator',[sys.executable,'scripts/check_axioms.py',str(out/'all_target_lean_audit.log')],300)]
    if not failed:
        for task in tasks:
            run(*task)
            if failed:break
    after=source_inventory()
    dep_after=dependencies(root)
    guards=None
    if (out/'guards/SUMMARY.json').exists():
        g=json.loads((out/'guards/SUMMARY.json').read_text())
        guards={'passed':g['passed'],'suites':g['completed_suites'],'executions':g['total_executions']}
    complete=bool(not failed and len(records)==11 and len(fresh)==len(modules)
        and all(x['passed'] for x in fresh) and before==after and dep_before==dep_after
        and guards and guards['passed'] and guards['suites']==57)
    result={'version':'v45','started_at_utc':started,'finished_at_utc':dt.datetime.now(dt.timezone.utc).isoformat(),
        'base_commit':base,'lean_version':version,'lean_executable':lean,
        'source_inputs':before,'source_unchanged':before==after,
        'source_inventory_sha256':hashlib.sha256(json.dumps(before,sort_keys=True).encode()).hexdigest(),
        'dependencies_before':dep_before,'dependencies_after':dep_after,
        'checks':records,'expected_stages':11,'fresh_module_evidence':fresh,
        'fresh_new_modules':sum(x['passed'] for x in fresh),'new_modules':len(modules),
        'guard_summary':guards,'audit_counts':[len(s) for s in fixed],
        'full_build_performed':any(x['name']=='fresh_complete_build' and x['exit_code']==0 for x in records),
        'older_dependency_artifacts_reused':True,'alternative_kernel_replay_claimed':False,
        'full_paper_complete':False,'publication_performed_at_verification_time':False,
        'hosted_ci_requested_at_verification_time':False,'passed':complete,'exit_code':0 if complete else 1}
    (out/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n')
    print('V45_FINAL_RESULT',json.dumps({k:result[k] for k in ['passed','fresh_new_modules','guard_summary','source_unchanged','audit_counts']}),flush=True)
    return result['exit_code']
if __name__=='__main__':raise SystemExit(main())

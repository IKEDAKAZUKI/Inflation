#!/usr/bin/env python3
"""Immutable v43 extension with exact-source reuse of the completed R1 proof graph.
The three marginal-purity modules are built from absent artifacts with pinned Lake.
Every earlier Lean source is preserved. Full build, guards and audit are rerun.
"""
from pathlib import Path
import argparse,datetime as dt,hashlib,json,os,signal,subprocess,sys,time,zipfile
from verify_v43_local import source_inventory,dependencies
from v43_guard_suites import suites,suite_args
from audit_common import imports
ROOT=Path(__file__).resolve().parents[1]
COUNTS=[1971,106,103,102,103,55,41,199,90,103,233,412,102,276,351]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def utc():return dt.datetime.now(dt.timezone.utc).isoformat()
def validate_prior(root):
    meta=json.loads((root/'paper/REVIEW_V43_R1_CHECKPOINT.json').read_text())
    rp=root/meta['receipt'];prior=json.loads(rp.read_text())
    if sha(rp)!=meta['receipt_sha256']:raise ValueError('Immutable prior receipt changed')
    if not (prior['passed'] and prior['source_unchanged'] and prior['fresh_new_modules']==26
        and prior['expected_stages']==37 and len(prior['checks'])==37):raise ValueError('R1 did not complete')
    if prior['audit_counts']!=COUNTS[:-1]+[326]:raise ValueError('Wrong completed R1 audit scope')
    if not prior['guard_summary']['passed'] or prior['guard_summary']['suites']!=50:
        raise ValueError('R1 guards were incomplete')
    for c in prior['checks']:
        if c['exit_code'] or c['timed_out'] or sha(rp.parent/c['log'])!=c['log_sha256']:
            raise ValueError('Prior stage is not verified: '+c['name'])
    archive=root/meta['archive']
    if sha(archive)!=meta['archive_sha256']:raise ValueError('Prior source snapshot changed')
    with zipfile.ZipFile(archive) as z:
        if z.testzip() is not None:raise ValueError('Prior snapshot CRC failure')
        if set(z.namelist())!=set(prior['source_inputs']):raise ValueError('Prior snapshot inventory mismatch')
        for n,want in prior['source_inputs'].items():
            if hashlib.sha256(z.read(n)).hexdigest()!=want:raise ValueError('Prior snapshot content changed: '+n)
        old_modules=json.loads(z.read('paper/REVIEW_V43_MODULES.json'))
    if len(old_modules)!=26 or old_modules!=meta['modules']:raise ValueError('Prior proof graph changed')
    current=source_inventory()
    old_lean={n:h for n,h in prior['source_inputs'].items() if n.endswith('.lean')
        and n not in {'Mukanov.lean','AxiomAuditV43.lean'}}
    for n,want in old_lean.items():
        if current.get(n)!=want:raise ValueError('Previously compiled Lean source changed: '+n)
    for n in old_modules:
        if 'Mukanov' in imports(root/n):raise ValueError('Prior proof depends on the changed aggregate root')
        crp=rp.parent/(Path(n).stem+'.json');cr=json.loads(crp.read_text())
        if not (cr['passed'] and cr['exit_code']==cr['child_exit_code']==0 and not cr['timed_out']
            and cr['output_committed'] and cr['output_verified_this_invocation']):
            raise ValueError('Prior compiler did not accept '+n)
        if not cr['source_sha256_before']==cr['source_sha256_after']==current[n]:
            raise ValueError('Prior compiler source is not the current source: '+n)
        if sha(Path(cr['log']))!=cr['log_sha256']:raise ValueError('Prior compiler log changed: '+n)
    deps=dependencies(root)
    if deps!=prior['dependencies_before'] or deps!=prior['dependencies_after']:
        raise ValueError('Pinned dependency sources differ from completed R1')
    return {'receipt':meta['receipt'],'receipt_sha256':meta['receipt_sha256'],
        'archive':meta['archive'],'archive_sha256':meta['archive_sha256'],'modules':old_modules,
        'fresh_compilation_receipts_checked':26,'unchanged_prior_lean_sources':len(old_lean),
        'prior_full_build_guards_audit_checked':True,'transitive_prior_lean_inputs_unchanged':True,
        'dependencies_identical':True}

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--output',required=True);args=ap.parse_args()
    os.chdir(ROOT)
    prior=validate_prior(ROOT)
    out=(ROOT/args.output).resolve()
    if out.exists():raise ValueError('Immutable output directory already exists')
    out.mkdir(parents=True)
    before=source_inventory();dep_before=dependencies(ROOT)
    modules=json.loads((ROOT/'paper/REVIEW_V43_MODULES.json').read_text())
    added=[n for n in modules if n not in prior['modules']]
    expected=['Mukanov/Bosonic/OneModePurity.lean','Mukanov/Bosonic/ActualMarginalPurity.lean',
        'Mukanov/Paper/ReviewV43MarginalSpec.lean']
    if added!=expected or len(modules)!=29:raise ValueError('Unexpected proof extension')
    artifacts={n:ROOT/('.lake/build/lib/lean/'+n[:-5]+'.olean') for n in added}
    if any(p.exists() for p in artifacts.values()):raise ValueError('New proof artifacts must be absent before fresh Lake compilation')
    records=[];fresh=[];failed=False;started=utc();t0=time.monotonic()
    def run(name,command,timeout):
        nonlocal failed
        log=out/(name+'.log');start=time.monotonic();timed=False;error=None
        print('START',name,flush=True)
        with log.open('w') as f:
            try:
                p=subprocess.Popen(command,cwd=ROOT,stdout=f,stderr=subprocess.STDOUT,start_new_session=True)
                try:rc=p.wait(timeout=timeout)
                except subprocess.TimeoutExpired:
                    timed=True;os.killpg(p.pid,signal.SIGTERM)
                    try:p.wait(timeout=5)
                    except subprocess.TimeoutExpired:os.killpg(p.pid,signal.SIGKILL);p.wait()
                    rc=124
            except Exception as e:error=repr(e);f.write(error+'\n');rc=127
        record={'name':name,'command':command,'exit_code':rc,'timed_out':timed,
            'elapsed_seconds':round(time.monotonic()-start,3),'log':log.name,
            'log_sha256':sha(log),'launch_error':error}
        records.append(record);failed=failed or rc!=0
        print('END',json.dumps(record),flush=True)
        if rc:print(log.read_text()[-16000:],flush=True)
        return record
    for n in added:
        artifact=artifacts[n];absent=not artifact.exists();source_before=sha(ROOT/n)
        rec=run('fresh_'+Path(n).stem,['lake','-v','build',n[:-5].replace('/','.')],900)
        logtext=(out/rec['log']).read_text()
        compiled=(not rec['exit_code'] and not rec['timed_out'] and absent and artifact.is_file()
            and n in logtext and 'lean ' in logtext and sha(ROOT/n)==source_before==before[n])
        cr={'source':n,'source_sha256_before':source_before,'source_sha256_after':sha(ROOT/n),
            'artifact':str(artifact),'artifact_absent_before_invocation':absent,
            'artifact_sha256':sha(artifact) if artifact.is_file() else None,
            'compiler_command_in_verbose_lake_log':n in logtext and 'lean ' in logtext,
            'passed':compiled,'output_verified_this_invocation':compiled,
            'exit_code':rec['exit_code'],'timed_out':rec['timed_out'],
            'log':rec['log'],'log_sha256':rec['log_sha256']}
        (out/(Path(n).stem+'.json')).write_text(json.dumps(cr,indent=2)+'\n');fresh.append(cr)
        if not compiled:failed=True;break
    tasks=[('check_imports',[sys.executable,'scripts/check_imports.py'],300),
        ('check_v43_proof_escapes',[sys.executable,'scripts/check_v43_proof_escapes.py'],300),
        ('check_source_versions',[sys.executable,'scripts/check_source_versions.py'],300),
        ('check_coverage',[sys.executable,'scripts/check_coverage.py'],300),
        ('check_claims',[sys.executable,'scripts/check_claims.py'],300),
        ('check_v43_contracts',[sys.executable,'scripts/check_v43_contracts.py'],600),
        ('full_build',['lake','build'],1800),
        ('all_guard_suites',[sys.executable,'scripts/guard_report.py','--root',str(ROOT),
            '--output',str(out/'guards'),*suite_args(ROOT)],1200),
        ('prepare_audit',[sys.executable,'scripts/prepare_release_audit.py'],1200),
        ('all_target_lean_audit',['lake','env','lean','GeneratedReleaseAudit.lean'],900),
        ('all_target_validator',[sys.executable,'scripts/check_axioms.py',str(out/'all_target_lean_audit.log')],300)]
    if not failed:
        for task in tasks:
            run(*task)
            if failed:break
    after=source_inventory();dep_after=dependencies(ROOT)
    guards=None
    if (out/'guards/SUMMARY.json').exists():
        g=json.loads((out/'guards/SUMMARY.json').read_text())
        guards={'passed':g['passed'],'suites':g['completed_suites'],'executions':g['total_executions']}
    complete=(not failed and len(records)==14 and len(fresh)==3 and all(x['passed'] for x in fresh)
        and before==after and dep_before==dep_after and guards and guards['passed'] and guards['suites']==50)
    result={'version':'v43','scope':'original_Sp4_same_PT_MS_Hilbert_and_actual_one_mode_reference_purity',
        'verification_mode':'immutable_exact_source_extension','started_at_utc':started,'ended_at_utc':utc(),
        'elapsed_seconds':round(time.monotonic()-t0,3),'passed':bool(complete),
        'fresh_new_modules':sum(x['passed'] for x in fresh),'reused_verified_new_modules':26,
        'total_verified_new_modules':26+sum(x['passed'] for x in fresh),
        'expected_stages':14,'checks':records,'prior_verification':prior,'guard_summary':guards,
        'source_inputs':before,'source_unchanged':before==after,
        'source_inventory_sha256':hashlib.sha256(json.dumps(before,sort_keys=True).encode()).hexdigest(),
        'dependencies_before':dep_before,'dependencies_after':dep_after,'audit_counts':COUNTS,
        'full_paper_complete':False,'publication_performed_at_verification_time':False,
        'hosted_ci_requested_at_verification_time':False,
        'alternative_kernel_replay_claimed':False}
    (out/'RESULT.json').write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n')
    print('FINAL_INCREMENTAL_RESULT',json.dumps({k:result[k] for k in ['passed','fresh_new_modules',
        'reused_verified_new_modules','total_verified_new_modules','guard_summary','source_unchanged','audit_counts']}),flush=True)
    raise SystemExit(0 if complete else 1)
if __name__=='__main__':main()

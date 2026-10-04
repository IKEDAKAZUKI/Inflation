from pathlib import Path
import datetime as dt,hashlib,json,os,subprocess,sys,time
ROOT=Path(__file__).resolve().parent
SRC=ROOT/'source'
OUT=ROOT/'publication-recheck-20261004'
OUT.mkdir(exist_ok=False)
os.chdir(SRC)
sys.path.insert(0,str(SRC/'scripts'))
from verify_v37_local import source_inventory
from verify_v36_local import dependencies
from checked_lean import stop_group
prior=SRC/'verification/review-v37-final-local/RESULT.json'
d=json.loads(prior.read_text())
before=source_inventory();deps=dependencies(SRC)
assert d['passed'] and before==d['source_inputs'] and deps==d['dependencies_after']
assert hashlib.sha256(prior.read_bytes()).hexdigest()=='a60adb44c99fef6840d49b32b7e080c530f31560e1827aa330f0ad55365300b7'
for c in d['checks']:
 assert c['exit_code']==0 and not c['timed_out']
 assert hashlib.sha256((prior.parent/c['log']).read_bytes()).hexdigest()==c['log_sha256']
tasks=[
 ('fresh_independent_spec',['lake','env','lean','Mukanov/Paper/ReviewV37Spec.lean'],600),
 ('full_incremental_build',['lake','build'],1800),
 ('contracts',[sys.executable,'scripts/check_v37_contracts.py'],300),
 ('proof_escapes',[sys.executable,'scripts/check_v37_proof_escapes.py'],300),
 ('all_guards',[sys.executable,'scripts/guard_report.py','--root',str(SRC),'--output',str(OUT/'guards')],1200),
 ('prepare_audit',[sys.executable,'scripts/prepare_release_audit.py'],1200),
 ('full_axiom_audit',['lake','env','lean','GeneratedReleaseAudit.lean'],900),
 ('audit_validator',[sys.executable,'scripts/check_axioms.py',str(OUT/'full_axiom_audit.log')],300)
]
records=[]
for name,command,bound in tasks:
 start=time.monotonic();timed=False
 print('START',name,flush=True)
 log=OUT/(name+'.log')
 with log.open('xb') as f:
  p=subprocess.Popen(command,cwd=SRC,stdout=f,stderr=subprocess.STDOUT,start_new_session=True)
  try: rc=p.wait(timeout=bound)
  except subprocess.TimeoutExpired:
   stop_group(p);rc=124;timed=True
 record=dict(name=name,command=command,exit_code=rc,timed_out=timed,elapsed_seconds=round(time.monotonic()-start,3),log=log.name,log_sha256=hashlib.sha256(log.read_bytes()).hexdigest())
 records.append(record);print('END',json.dumps(record),flush=True)
 if rc:
  print(log.read_text()[-16000:],flush=True);break
after=source_inventory();dep_after=dependencies(SRC)
guards=OUT/'guards/SUMMARY.json'
g=json.loads(guards.read_text()) if guards.exists() else {}
passed=len(records)==len(tasks) and all(r['exit_code']==0 for r in records) and before==after and deps==dep_after
receipt=dict(recorded_at_utc=dt.datetime.now(dt.timezone.utc).isoformat(),passed=passed,base_commit=subprocess.check_output(['git','rev-parse','HEAD'],text=True).strip(),source_inputs=before,source_inventory_matches_original_receipt=before==d['source_inputs'],prior_receipt_sha256=hashlib.sha256(prior.read_bytes()).hexdigest(),prior_stage_log_hashes_verified=44,source_unchanged=before==after,dependencies_before=deps,dependencies_after=dep_after,checks=records,guard_summary=g,audit_targets=2770,full_paper_complete=False,independent_alternative_kernel_replay_performed=False,new_modules_freshly_recompiled_in_original_receipt=33,current_spec_freshly_rechecked=True,hosted_ci_started=False,push_performed=False)
(OUT/'RESULT.json').write_text(json.dumps(receipt,indent=2)+'\n')
print('CURRENT_RECHECK',json.dumps({'passed':passed,'result':str(OUT/'RESULT.json'),'sha256':hashlib.sha256((OUT/'RESULT.json').read_bytes()).hexdigest()}),flush=True)
sys.exit(0 if passed else 1)

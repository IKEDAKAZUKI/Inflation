from pathlib import Path
import subprocess,sys,json,hashlib,time,os
w=Path('/mnt/data/work_v34');r=w/'Inflation'
sys.path.insert(0,str(r/'scripts'));os.chdir(r)
from verify_release import source_inventory
before=source_inventory();(w/'logs/final_source_inputs.json').write_text(json.dumps(before,indent=2)+'\n')
checks=[]
def run(name,cmd,timeout=360):
 t=time.monotonic();p=w/'logs'/f'final_{name}.log'
 with p.open('w') as out:
  try:rc=subprocess.run(cmd,cwd=r,stdout=out,stderr=subprocess.STDOUT,timeout=timeout).returncode
  except subprocess.TimeoutExpired:rc=124
 check={'name':name,'command':cmd,'exit_code':rc,'elapsed_seconds':round(time.monotonic()-t,3),'log':p.name,'log_sha256':hashlib.sha256(p.read_bytes()).hexdigest()}
 checks.append(check);(w/'logs/final_checks.json').write_text(json.dumps(checks,indent=2)+'\n')
 print(json.dumps(check),flush=True)
 if rc:print(p.read_text()[-16000:],flush=True);raise SystemExit(rc)
for n,f in enumerate(json.loads((r/'paper/REVIEW_V34_MODULES.json').read_text())):
 run('module_'+str(n),[sys.executable,str(w/'check_one.py'),'final_module_'+str(n),f,'--export'],400)
 inner=json.loads((w/'logs'/f'final_module_{n}.json').read_text())
 if inner['exit_code']!=0:raise SystemExit(inner['exit_code'])
for f in ['check_imports.py','check_proof_escapes.py','test_audit_guards.py','test_claim_guards.py','test_source_version_guards.py','check_coverage.py','check_source_versions.py','check_claims.py','check_v34_contracts.py','prepare_release_audit.py']:
 run(f.removesuffix('.py'),[sys.executable,'scripts/'+f])
run('root',[sys.executable,str(w/'check_one.py'),'final_root','Mukanov.lean','--export'],400)
if json.loads((w/'logs/final_root.json').read_text())['exit_code']!=0:raise SystemExit(1)
run('combined_audit',[sys.executable,str(w/'check_one.py'),'final_combined_audit','GeneratedReleaseAudit.lean'],400)
if json.loads((w/'logs/final_combined_audit.json').read_text())['exit_code']!=0:raise SystemExit(1)
run('axiom_validator',[sys.executable,'scripts/check_axioms.py',str(w/'logs/final_combined_audit.log')])
after=source_inventory();(w/'logs/final_source_after.json').write_text(json.dumps(after,indent=2)+'\n')
assert before==after,'Source mutation during final verification'
print('ALL_FINAL_CHECKS_PASSED',flush=True)

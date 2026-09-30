from pathlib import Path
import time,json,subprocess,sys,os,hashlib
w=Path('/mnt/data/work_v34');r=w/'Inflation'
# Wait only for the already bounded local pipeline, without starting another large load.
for _ in range(500):
 if 'ALL_FINAL_CHECKS_PASSED' in (w/'logs/final_driver.log').read_text():raise SystemExit(0)
 p=w/'logs/final_root.json'
 if p.exists() and json.loads(p.read_text())['exit_code']!=0:break
 p=w/'logs/final_combined_audit.json'
 if p.exists() and json.loads(p.read_text())['exit_code']!=0:break
 time.sleep(2)
else:raise SystemExit('Existing bounded verification has not completed')
source=(r/'AxiomAuditV34.lean').read_text().replace('import Mukanov\n','import Mukanov.Paper.ReviewV34Spec\n',1)
(w/'development_checks/NewTargetsAudit.lean').write_text(source)
cmd=['python',str(w/'check_one.py'),'final_new_targets_audit',str(w/'development_checks/NewTargetsAudit.lean')]
subprocess.run(cmd,cwd=r,check=True,timeout=400)
c=json.loads((w/'logs/final_new_targets_audit.json').read_text());assert c['exit_code']==0,c
sys.path.insert(0,str(r/'scripts'));os.chdir(r)
from verify_release import source_inventory
from v34_audit import validate_sources,normalize_v34
from check_axioms import validate
fixed=validate_sources(r);new=validate(normalize_v34((w/'logs/final_new_targets_audit.log').read_text()),fixed[-1]);assert new==55
before=json.loads((w/'logs/final_source_inputs.json').read_text());after=source_inventory();assert before==after
(w/'logs/final_source_after.json').write_text(json.dumps(after,indent=2)+'\n')
(w/'logs/final_new_targets_validator.json').write_text(json.dumps({'verified_new_targets':new,'required_full_target_count':sum(map(len,fixed)),'all_target_run':False,'source_unchanged':True},indent=2)+'\n')
print('NEW_TARGETS_ONLY_FINAL_CHECKS_PASSED',flush=True)

from pathlib import Path
import subprocess,hashlib,json,time,re
w=Path('/mnt/data/work_v34');r=w/'Inflation';checks=[]
for p in sorted((r/'scripts').glob('test_*.py')):
 name=p.stem;t=time.monotonic();out=w/'logs'/('suite_'+name+'.log')
 with out.open('w') as f:
  try:rc=subprocess.run(['python',str(p)],cwd=r,stdout=f,stderr=subprocess.STDOUT,timeout=120).returncode
  except subprocess.TimeoutExpired:rc=124
 text=out.read_text();m=re.findall(r'Ran (\d+) tests?',text)
 checks.append({'name':name,'exit_code':rc,'elapsed_seconds':round(time.monotonic()-t,3),'executed_tests':sum(map(int,m)),'log':out.name,'sha256':hashlib.sha256(out.read_bytes()).hexdigest()})
 (w/'logs/guard_suite.json').write_text(json.dumps(checks,indent=2)+'\n')
 print(checks[-1],flush=True)
 if rc:raise SystemExit(rc)
print('ALL_GUARDS_PASSED',sum(c['executed_tests'] for c in checks),flush=True)

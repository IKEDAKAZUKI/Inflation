import os,sys,subprocess,json,time,hashlib
from pathlib import Path
w=Path('/mnt/data/work_v34');root=w/'Inflation'
name,path=sys.argv[1:3]
paths=[w/'env/project/.lake/packages'/n/'.lake/build/lib/lean' for n in ['Cli','batteries','Qq','aesop','proofwidgets','importGraph','LeanSearchClient','plausible','mathlib']]+[root/'.lake/build/lib/lean',w/'env/toolchain/lib/lean']
env=os.environ.copy();env['LEAN_PATH']=':'.join(map(str,paths));env['PATH']=str(w/'env/toolchain/bin')+':'+env['PATH']
cmd=[str(w/'env/toolchain/bin/lean'),'-j','1']
if '--export' in sys.argv:
 out=root/'.lake/build/lib/lean'/Path(path).with_suffix('.olean');out.parent.mkdir(parents=True,exist_ok=True);cmd+=['-o',str(out)]
cmd+=[path]
t=time.time(); sha=hashlib.sha256((root/path).read_bytes()).hexdigest();f=(w/'logs'/f'{name}.log').open('w')
try:
 r=subprocess.run(cmd,cwd=root,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=360)
 code=r.returncode
except subprocess.TimeoutExpired: code=124
f.close()
(w/'logs'/f'{name}.json').write_text(json.dumps({'command':cmd,'exit_code':code,'elapsed_s':time.time()-t,'sha256':sha,'path':path},indent=2))

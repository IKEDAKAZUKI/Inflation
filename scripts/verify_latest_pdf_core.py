#!/usr/bin/env python3
"""Fresh, bounded verification of the exact attached-PDF analytic entry.
Only generated objects of the nine new modules are moved aside. Earlier
analytic dependencies are reused with pinned source and version checks.
"""
from pathlib import Path
import argparse,datetime as dt,hashlib,json,os,shutil,subprocess,sys,time
from checked_lean import stop_group
from verify_v36_local import dependencies
from latest_pdf_core_audit import check,load,sha

def utc():return dt.datetime.now(dt.timezone.utc).isoformat()
def source_inventory(root):
 m=load(root/'paper/LATEST_PDF_V48_MANIFEST.json')
 names=set(m['core_closure'])|set(load(root/'paper/LATEST_PDF_V48_FROZEN.json'))
 names.update(['paper/LATEST_PDF_V48_FROZEN.json','scripts/latest_pdf_core_audit.py',
   'Mukanov.lean','README.md','FORMALIZATION_STATUS.md'])
 return {n:sha(root/n) for n in sorted(names)}

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--output',required=True,type=Path);args=ap.parse_args()
 root=Path.cwd().resolve();out=args.output.resolve()
 if out.exists():raise ValueError('Choose a new immutable verification directory')
 accepted=check(root);manifest=load(root/'paper/LATEST_PDF_V48_MANIFEST.json')
 before=source_inventory(root);dbefore=dependencies(root)
 out.mkdir(parents=True)
 archive=root.parent/(out.name+'-warm-generated')
 if archive.exists():raise ValueError('Generated-artifact archive already exists')
 archive.mkdir()
 moved=[]
 for n in manifest['new_modules']:
  stem=n[:-5]
  for folder in ['.lake/build/lib/lean','.lake/build/ir']:
   base=root/folder/stem
   for p in sorted(base.parent.glob(base.name+'.*')):
    if p.is_file():
     dest=archive/p.relative_to(root);dest.parent.mkdir(parents=True,exist_ok=True)
     h=sha(p);shutil.move(str(p),str(dest));moved.append({'path':str(p.relative_to(root)),'sha256':h})
 fresh={n:not (root/('.lake/build/lib/lean/'+n[:-5]+'.olean')).exists() for n in manifest['new_modules']}
 if not all(fresh.values()):raise ValueError('A new object survived fresh-build preparation')
 (out/'FRESH_BUILD_PREPARATION.json').write_text(json.dumps({'new_sources':manifest['new_modules'],
   'absent_before':fresh,'warm_objects_moved':moved,'old_source_or_dependency_object_removed':False},indent=2)+'\n')
 start=utc();records=[];failed=False
 def run(name,cmd,timeout):
  nonlocal failed
  log=out/(name+'.log');t=time.monotonic();timed=False;launch_error=None
  print('START',name,flush=True)
  with log.open('xb') as f:
   try:
    p=subprocess.Popen(cmd,cwd=root,stdout=f,stderr=subprocess.STDOUT,start_new_session=True)
    try:code=p.wait(timeout=timeout);code=code if code>=0 else 128-code
    except subprocess.TimeoutExpired:stop_group(p);code=124;timed=True
   except OSError as e:launch_error=str(e);f.write((launch_error+'\n').encode());code=125
  item={'name':name,'command':cmd,'exit_code':code,'timed_out':timed,'elapsed_seconds':round(time.monotonic()-t,3),
    'log':log.name,'log_sha256':sha(log),'launch_error':launch_error}
  records.append(item);failed=failed or code!=0
  print('END',json.dumps(item),flush=True)
  if code:print(log.read_text()[-16000:],flush=True)
 tasks=[
  ('source_contract',[sys.executable,'scripts/latest_pdf_core_audit.py','source'],300),
  ('historical_contract',[sys.executable,'scripts/check_v47_contracts.py'],300),
  ('source_versions',[sys.executable,'scripts/check_source_versions.py'],300),
  ('source_coverage',[sys.executable,'scripts/check_coverage.py'],300),
  ('historical_claims',[sys.executable,'scripts/check_claims.py'],300),
  ('import_reachability',[sys.executable,'scripts/check_imports.py'],300),
  ('global_proof_escape',[sys.executable,'scripts/check_v47_proof_escapes.py'],300),
  ('targeted_guard_suite',[sys.executable,'scripts/test_latest_pdf_core.py'],600),
  ('fresh_core_build',['lake','-v','build',manifest['entry']],1800),
  ('core_type_dump',['lake','env','lean','LatestPDFCoreTypeAudit.lean'],900),
  ('core_type_validator',[sys.executable,'scripts/latest_pdf_core_audit.py','types',str(out/'core_type_dump.log')],300),
  ('core_axiom_dump',['lake','env','lean','LatestPDFCoreAxiomAudit.lean'],900),
  ('core_axiom_validator',[sys.executable,'scripts/latest_pdf_core_audit.py','axioms',str(out/'core_axiom_dump.log')],300)]
 for task in tasks:
  run(*task)
  if failed:break
 artifacts=[];buildtext=(out/'fresh_core_build.log').read_text() if (out/'fresh_core_build.log').exists() else ''
 for n in manifest['new_modules']:
  p=root/('.lake/build/lib/lean/'+n[:-5]+'.olean');mod=n[:-5].replace('/','.')
  compiled=(n in buildtext and 'lean ' in buildtext) or ('Built '+mod in buildtext)
  artifacts.append({'source':n,'source_sha256':sha(root/n),'artifact_absent_before':fresh[n],
   'compiler_invocation_observed':compiled,'output':str(p.relative_to(root)),
   'output_sha256':sha(p) if p.is_file() else None})
 after=source_inventory(root);dafter=dependencies(root)
 try:check_after=check(root);final_contract=True
 except Exception as e:check_after={'error':repr(e)};final_contract=False
 passed=bool(not failed and len(records)==13 and before==after and dbefore==dafter and final_contract
  and all(x['artifact_absent_before'] and x['compiler_invocation_observed'] and x['output_sha256'] for x in artifacts))
 result={'version':'v48','started_at_utc':start,'finished_at_utc':utc(),
  'parent_commit':manifest['parent_commit'],'authoritative_source':load(root/'paper/LATEST_PDF_SOURCE_V48.json')['pdf'],
  'scope':'Latest attached PDF Theorems 1 and 2 with analytic prerequisites and stated corollaries',
  'entry':manifest['entry'],'new_modules':len(manifest['new_modules']),
  'analytic_project_modules':len(manifest['core_closure']),'independent_full_type_specifications':manifest['independent_statements'],
  'axiom_targets':len(manifest['axiom_targets']),'printed_type_targets':len(manifest['type_targets']),
  'source_inputs':before,'source_inventory_sha256':hashlib.sha256(json.dumps(before,sort_keys=True).encode()).hexdigest(),
  'source_unchanged':before==after,'dependencies_before':dbefore,'dependencies_after':dafter,
  'checks':records,'expected_stages':13,'fresh_module_evidence':artifacts,'source_contract_after':check_after,
  'all_new_modules_fresh_in_this_invocation':all(x['artifact_absent_before'] and x['compiler_invocation_observed'] for x in artifacts),
  'old_analytic_dependency_artifacts_reused':True,'whole_repository_numeric_build_performed':False,
  'old_6970_target_audit_rerun':False,'alternative_kernel_replay_claimed':False,
  'latest_pdf_theorem1_complete':passed,'latest_pdf_theorem2_complete':passed,
  'exact_BD_transport_corollary_verified':passed,'preserved_constant_coupling_analytic_separation_rechecked':passed,
  'full_paper_complete':False,'compact_parameter_uniformity_newly_proved':False,
  'new_hosted_CI_requested':False,'matching_head_hosted_success_claimed':False,
  'publication_performed_at_verification_time':False,'passed':passed,'exit_code':0 if passed else 1}
 (out/'RESULT.json').write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n')
 print('LATEST_PDF_CORE_FINAL',json.dumps({k:result[k] for k in ['passed','new_modules','axiom_targets','printed_type_targets',
  'latest_pdf_theorem1_complete','latest_pdf_theorem2_complete','full_paper_complete','source_unchanged']}),flush=True)
 return result['exit_code']
if __name__=='__main__':raise SystemExit(main())

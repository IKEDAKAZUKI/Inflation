#!/usr/bin/env python3
"""Source, complete-type and axiom checks for the authoritative PDF core.
The new analytic verification does not reinterpret the old numerical receipts.
"""
from pathlib import Path
import argparse,hashlib,json,re,sys
from audit_common import lean_code,imports

FROZEN_SHA='06b0ba3ec31f37a605490883968799e68e949cf5594c5c21d1370c64b5f3ee84'
PDF_SHA='9a1dd2d94e8b6fdf31a9c1073a3e967e9fed25a81308749589e4af66bea011ef'
REVIEW_SHA='bfadb302ab92a510a881c3525174b2b56ed6eb262654e2a3eff2054fb0a90407'
PARENT='216f75e5451e9dc735e04358d14f23c464180568'
ALLOW={'Classical.choice','Quot.sound','propext'}
SPEC='Mukanov/Paper/LatestPDFCoreSpec.lean'
FORBIDDEN=re.compile(r'(?<![\w.])(sorry|admit|axiom|native_decide|sorryAx|unsafe|implemented_by|extern)(?!\w)')

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def load(p):return json.loads(p.read_text())
def compact(s):return re.sub(r'\s+','',s)
def verify_hashes(root,expected):
 for name,want in expected.items():
  p=root/name
  if not p.is_file() or p.is_symlink() or sha(p)!=want:raise ValueError('Source fingerprint changed: '+name)

def core_closure(root,entry):
 seen=set();active=set()
 def visit(m):
  if m=='Mukanov':raise ValueError('Analytic entry imported the whole numerical root')
  if m in active:raise ValueError('Core import cycle: '+m)
  if m in seen:return
  p=root/(m.replace('.','/')+'.lean')
  if not p.is_file():raise ValueError('Missing core dependency: '+m)
  active.add(m)
  for x in imports(p):
   if x=='Mukanov' or x.startswith('Mukanov.'):visit(x)
  active.remove(m);seen.add(m)
 visit(entry)
 bad=[m for m in seen if any(k in m for k in ['.FiniteTurn.Cells.','.ObservationInteger.','.OriginalFiniteTurnBenchmarks','.OriginalObservation'])]
 if bad:raise ValueError('Numerical certificate leaked into analytic target: '+repr(bad))
 return {m.replace('.','/')+'.lean':sha(root/(m.replace('.','/')+'.lean')) for m in sorted(seen)}

def validate_spec_text(text,statements):
 code=lean_code(text)
 for name,entry in statements.items():
  m=re.search(r'^def '+re.escape(name)+r'\s*:\s*Prop\s*:=\s*(.*?)(?=\ntheorem )',code,re.M|re.S)
  if not m or compact(m[1])!=compact(entry['statement']):raise ValueError('Full PDF-facing type changed: '+name)
 t2=statements['Theorem2']['statement']
 if 'LatestPDFTheorem2Conclusion' in t2 or 'LatestPDFUVHypotheses' in t2:
  raise ValueError('Primary specification must spell out source assumptions and output fields')
 if t2.count('∃ W : ℝ → Mat4')!=1 or t2.count('∃ M : ℝ → PositiveModes')!=1:
  raise ValueError('State and channel conclusions must share one constructed W and M')
 return len(statements)

def validate_boundary_text(text):
 code=lean_code(text)
 m=re.search(r'def GeneralUVPositiveFrequencyBoundary.*?: Prop :=(.*?)(?=\ntheorem )',code,re.S)
 if not m:raise ValueError('Independent BD definition missing')
 body=m[1]
 if any(s in body for s in ['modeCovariance','symplecticVacuumCovariance','LatestPDFTheorem2Conclusion','W x']):
  raise ValueError('BD boundary has been defined by its desired covariance or normalized solution')
 for s in ['LocallyACPositiveModes','HasDerivAt M','d.rawGenerator','d.rawFrame','positiveFrequencyFrame']:
  if s not in body:raise ValueError('Independent BD boundary condition lost: '+s)

def validate_log_base(text,start,end):
 if text.count(start)!=1 or text.count(end)!=1 or text.index(start)>=text.index(end):
  raise ValueError('Missing, repeated or unordered verification markers')
 if re.search(r'\berror(?:\(|:)|\bsorryAx\b|\bnative_decide\b',text):
  raise ValueError('Lean diagnostic or forbidden axiom in verification output')
 return text.split(start,1)[1].split(end,1)[0]

def validate_axioms_text(text,targets):
 body=validate_log_base(text,'LATEST_PDF_V48_AXIOMS_BEGIN','LATEST_PDF_V48_AXIOMS_END')
 hits=[]
 pattern=r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
 for m in re.finditer(pattern,body,re.S):
  raw_deps=re.sub(r'\.\{[^{}]*\}', '', m[2] or '')
  deps={x.strip() for x in raw_deps.split(',') if x.strip()}
  if not deps<=ALLOW:raise ValueError('Unsupported axiom dependency: '+m[1]+' '+repr(deps-ALLOW))
  hits.append(m[1])
 if len(hits)!=len(set(hits)):raise ValueError('Duplicate declaration in audit')
 if set(hits)!=set(targets) or len(hits)!=len(targets):
  raise ValueError('Incomplete or substituted audit. Missing '+repr(sorted(set(targets)-set(hits)))+' unexpected '+repr(sorted(set(hits)-set(targets))))
 return {'targets':len(hits),'allowlist':sorted(ALLOW),'passed':True}

def validate_types_text(text,targets):
 body=validate_log_base(text,'LATEST_PDF_V48_TYPES_BEGIN','LATEST_PDF_V48_TYPES_END')
 for n in targets:
  if n not in body:raise ValueError('Full-type output missing: '+n)
 for n in ['Mukanov.LatestPDFCoreSpec.Theorem1','Mukanov.LatestPDFCoreSpec.Theorem2',
           'Mukanov.GeneralUVPositiveFrequencyBoundary','Mukanov.LatestPDFUVHypotheses']:
  if n not in body:raise ValueError('Required primary or semantic type absent: '+n)
 return {'type_targets':len(targets),'passed':True}

def check(root):
 frozen=root/'paper/LATEST_PDF_V48_FROZEN.json'
 if sha(frozen)!=FROZEN_SHA:raise ValueError('Immutable latest-PDF contract changed')
 verify_hashes(root,load(frozen))
 source=load(root/'paper/LATEST_PDF_SOURCE_V48.json')
 if source['pdf']['sha256']!=PDF_SHA or sha(root/source['pdf']['path'])!=PDF_SHA:raise ValueError('Wrong authoritative PDF')
 if source['pdf']['pages']!=21 or source['pdf']['bytes']!=1185536:raise ValueError('Wrong latest PDF metadata')
 if source['feedback']['sha256']!=REVIEW_SHA or sha(root/source['feedback']['path'])!=REVIEW_SHA:raise ValueError('Wrong feedback')
 for k in ['matching_TeX_obtained','old_TeX_claimed_as_source_of_latest_PDF','latest_PDF_edited','old_source_registry_edited']:
  if source[k] is not False:raise ValueError('Unsupported manuscript provenance: '+k)
 verify_hashes(root,source['source_files'])
 parent=load(root/'paper/LATEST_PDF_V48_PARENT_INPUTS.json')
 if parent['parent_commit']!=PARENT:raise ValueError('Wrong preserved parent')
 verify_hashes(root,parent['files'])
 manifest=load(root/'paper/LATEST_PDF_V48_MANIFEST.json')
 if manifest['entry']!='Mukanov.Paper.LatestPDFCore':raise ValueError('Wrong analytic entry')
 actual=core_closure(root,manifest['entry'])
 if actual!=manifest['core_closure']:raise ValueError('Analytic dependency closure or source changed')
 for p in actual:
  code=lean_code((root/p).read_text())
  m=FORBIDDEN.search(code)
  if m:raise ValueError('Executable proof escape in '+p+': '+m[0])
 for p in manifest['new_modules']:
  if p not in actual:raise ValueError('New module outside checked entry: '+p)
  if '#eval' in lean_code((root/p).read_text()):raise ValueError('Runtime evaluation in a proof module')
 n=validate_spec_text((root/SPEC).read_text(),load(root/'paper/LATEST_PDF_V48_STATEMENTS.json'))
 validate_boundary_text((root/'Mukanov/Persistent/GeneralUVPositiveFrequency.lean').read_text())
 if 'import '+manifest['entry'] not in lean_code((root/'Mukanov.lean').read_text()):raise ValueError('Core entry is not rooted')
 for name,targets,kind in [('LatestPDFCoreAxiomAudit.lean',manifest['axiom_targets'],'axioms '),('LatestPDFCoreTypeAudit.lean',manifest['type_targets'],'')]:
  found=re.findall(r'^#print '+kind+r'([\w.\']+)$',(root/name).read_text(),re.M)
  if found!=targets:raise ValueError('Audit entry changed: '+name)
 return {'authoritative_pdf_sha256':PDF_SHA,'new_modules':len(manifest['new_modules']),
  'analytic_project_modules':len(actual),'full_type_specifications':n,'axiom_targets':len(manifest['axiom_targets']),
  'printed_type_targets':len(manifest['type_targets']),'protected_parent_files':len(parent['files']),
  'numerical_branches_built':False,'old_source_registries_preserved':True}

def main():
 ap=argparse.ArgumentParser();ap.add_argument('mode',choices=['source','axioms','types']);ap.add_argument('log',nargs='?')
 args=ap.parse_args();root=Path.cwd()
 if args.mode=='source':result=check(root)
 else:
  if not args.log:ap.error('a log is required')
  m=load(root/'paper/LATEST_PDF_V48_MANIFEST.json');text=Path(args.log).read_text()
  result=validate_axioms_text(text,m['axiom_targets']) if args.mode=='axioms' else validate_types_text(text,m['type_targets'])
 print(json.dumps(result,indent=2))
if __name__=='__main__':main()

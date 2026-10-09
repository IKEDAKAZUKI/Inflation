#!/usr/bin/env python3
"""All eighteen fixed target/spec generations in one mandatory Lean load."""
from pathlib import Path
import subprocess, sys
from v31_audit import validate_sources
from check_v30_contracts import check as check_v30
from check_v31_contracts import check
from check_v32_contracts import check as check_v32
from v32_audit import validate_sources as validate_v32_sources
from v33_audit import validate_sources as validate_v33_sources
from check_v33_contracts import check as check_v33
from check_v34_contracts import check as check_v34
from v34_audit import validate_sources as validate_v34_sources
check_v30(Path.cwd())
check(Path.cwd())
check_v32(Path.cwd())
check_v33(Path.cwd())
check_v34(Path.cwd())
from check_v35_contracts import check as check_v35
from v35_audit import validate_sources as validate_v35_sources
check_v35(Path.cwd())
from check_v36_contracts import check as check_v36
from v36_audit import validate_sources as validate_v36_sources
check_v36(Path.cwd())
from check_v37_contracts import check as check_v37
from v37_audit import validate_sources as validate_v37_sources
check_v37(Path.cwd())
subprocess.run([sys.executable, "scripts/check_v37_proof_escapes.py"], check=True)
for test in ("test_v30_audit_guards.py", "test_v30_contract_guards.py", "test_v31_audit_guards.py", "test_v31_contract_guards.py", "test_v32_audit_guards.py", "test_v32_contract_guards.py", "test_v33_audit_guards.py", "test_v33_contract_guards.py", "test_v34_audit_guards.py", "test_v34_contract_guards.py", "test_v35_audit_guards.py", "test_v35_contract_guards.py", "test_checked_lean_guards.py", "test_guard_report_guards.py", "test_v36_audit_guards.py", "test_v36_contract_guards.py", "test_proof_escape_scan_guards.py", "test_v37_audit_guards.py", "test_v37_contract_guards.py", "test_v37_scanner_guards.py"):
    subprocess.run([sys.executable, "scripts/"+test], check=True)
old, v30, v31, new = validate_v32_sources(Path.cwd())
fixed = validate_v33_sources(Path.cwd())
fixed = validate_v34_sources(Path.cwd())
fixed = validate_v35_sources(Path.cwd())
fixed = validate_v36_sources(Path.cwd())
fixed = validate_v37_sources(Path.cwd())
from check_v38_contracts import check as check_v38
from v38_audit import validate_sources as validate_v38_sources
check_v38(Path.cwd())
subprocess.run([sys.executable, "scripts/check_v38_proof_escapes.py"], check=True)
from check_v39_contracts import check as check_v39
from v39_audit import validate_sources as validate_v39_sources
check_v39(Path.cwd())
subprocess.run([sys.executable, "scripts/check_v39_proof_escapes.py"], check=True)
from check_v40_contracts import check as check_v40
from v40_audit import validate_sources as validate_v40_sources
from v40_guard_suites import suite_args
check_v40(Path.cwd())
subprocess.run([sys.executable, "scripts/check_v40_proof_escapes.py"], check=True)
# Preserve every earlier explicit guard above and execute the complete discovered
# suite set. Structured accounting comes from the unchanged guard reporter.
import tempfile, json
with tempfile.TemporaryDirectory(prefix="inflation-v40-guards-") as tmp:
    output=Path(tmp)/"guards"
    subprocess.run([sys.executable,"scripts/guard_report.py","--root",str(Path.cwd()),
                    "--output",str(output),*suite_args(Path.cwd())],check=True)
    report=json.loads((output/"SUMMARY.json").read_text())
    if not report['passed'] or report['completed_suites']!=41:
        raise ValueError('All 38 previous and three new guard suites must complete')
    print("V40_ALL_GUARD_RESULT "+json.dumps({
        'passed':report['passed'],'completed_suites':report['completed_suites'],
        'total_executions':report['total_executions']}),flush=True)
fixed = validate_v38_sources(Path.cwd())
fixed = validate_v39_sources(Path.cwd())
fixed = validate_v40_sources(Path.cwd())
from check_v41_contracts import check as check_v41
from v41_audit import validate_sources as validate_v41_sources
from v41_guard_suites import suites as v41_suites
check_v41(Path.cwd())
subprocess.run([sys.executable,"scripts/check_v41_proof_escapes.py"],check=True)
# The previous 41 suites above remain unchanged; execute the three additive suites.
new_suites=v41_suites(Path.cwd())[41:]
with tempfile.TemporaryDirectory(prefix="inflation-v41-additive-guards-") as tmp:
    output=Path(tmp)/"guards"
    args=[x for n in new_suites for x in ["--suite",n]]
    subprocess.run([sys.executable,"scripts/guard_report.py","--root",str(Path.cwd()),
        "--output",str(output),*args],check=True)
    report=json.loads((output/"SUMMARY.json").read_text())
    if not report['passed'] or report['completed_suites']!=3:
        raise ValueError('All three additive v41 suites must complete')
    print("V41_ADDITIVE_GUARD_RESULT "+json.dumps({'passed':True,
        'completed_suites':3,'total_executions':report['total_executions']}),flush=True)
fixed = validate_v41_sources(Path.cwd())
from check_v42_contracts import check as check_v42
from v42_audit import validate_sources as validate_v42_sources
from v42_guard_suites import suites as v42_suites
check_v42(Path.cwd())
subprocess.run([sys.executable,"scripts/check_v42_proof_escapes.py"],check=True)
# All previous executions above remain; add the three v42 suites.
new_v42_suites=v42_suites(Path.cwd())[44:]
with tempfile.TemporaryDirectory(prefix="inflation-v42-additive-guards-") as tmp:
    output=Path(tmp)/"guards"
    args=[x for n in new_v42_suites for x in ["--suite",n]]
    subprocess.run([sys.executable,"scripts/guard_report.py","--root",str(Path.cwd()),
        "--output",str(output),*args],check=True)
    report=json.loads((output/"SUMMARY.json").read_text())
    if not report['passed'] or report['completed_suites']!=3:
        raise ValueError('All three additive v42 suites must complete')
    print("V42_ADDITIVE_GUARD_RESULT "+json.dumps({'passed':True,
        'completed_suites':3,'total_executions':report['total_executions']}),flush=True)
fixed = validate_v42_sources(Path.cwd())
from check_v43_contracts import check as check_v43
from v43_audit import validate_sources as validate_v43_sources
from v43_guard_suites import suites as v43_suites
check_v43(Path.cwd())
subprocess.run([sys.executable,"scripts/check_v43_proof_escapes.py"],check=True)
new_v43_suites=v43_suites(Path.cwd())[47:]
with tempfile.TemporaryDirectory(prefix="inflation-v43-additive-guards-") as tmp:
    output=Path(tmp)/"guards"
    args=[x for n in new_v43_suites for x in ["--suite",n]]
    subprocess.run([sys.executable,"scripts/guard_report.py","--root",str(Path.cwd()),
        "--output",str(output),*args],check=True)
    report=json.loads((output/"SUMMARY.json").read_text())
    if not report['passed'] or report['completed_suites']!=3:
        raise ValueError('All three additive v43 suites must complete')
    print("V43_ADDITIVE_GUARD_RESULT "+json.dumps({'passed':True,
        'completed_suites':3,'total_executions':report['total_executions']}),flush=True)
fixed = validate_v43_sources(Path.cwd())
from check_v44_contracts import check as check_v44
from v44_audit import validate_sources as validate_v44_sources
from v44_guard_suites import suites as v44_suites
check_v44(Path.cwd())
subprocess.run([sys.executable,"scripts/check_v44_proof_escapes.py"],check=True)
new_v44_suites=v44_suites(Path.cwd())[50:]
with tempfile.TemporaryDirectory(prefix="inflation-v44-additive-guards-") as tmp:
    output=Path(tmp)/"guards"
    args=[x for n in new_v44_suites for x in ["--suite",n]]
    subprocess.run([sys.executable,"scripts/guard_report.py","--root",str(Path.cwd()),
        "--output",str(output),*args],check=True)
    report=json.loads((output/"SUMMARY.json").read_text())
    if not report['passed'] or report['completed_suites']!=3:
        raise ValueError('All three additive v44 suites must complete')
    print("V44_ADDITIVE_GUARD_RESULT "+json.dumps({'passed':True,
        'completed_suites':3,'total_executions':report['total_executions']}),flush=True)
fixed = validate_v44_sources(Path.cwd())
from check_v45_contracts import check as check_v45
from v45_audit import validate_sources as validate_v45_sources
from v45_guard_suites import suites as v45_suites
check_v45(Path.cwd())
subprocess.run([sys.executable,"scripts/check_v45_proof_escapes.py"],check=True)
with tempfile.TemporaryDirectory(prefix="inflation-v45-additive-guards-") as tmp:
    output=Path(tmp)/"guards"
    new_suites=v45_suites(Path.cwd())[53:]
    args=[x for n in new_suites for x in ["--suite",n]]
    subprocess.run([sys.executable,"scripts/guard_report.py","--root",str(Path.cwd()),
        "--output",str(output),*args],check=True)
    report=json.loads((output/"SUMMARY.json").read_text())
    if not report['passed'] or report['completed_suites']!=4:
        raise ValueError('All four additive v45 suites must complete')
    print("V45_ADDITIVE_GUARD_RESULT "+json.dumps({'passed':True,
        'completed_suites':4,'total_executions':report['total_executions']}),flush=True)
fixed = validate_v45_sources(Path.cwd())
from check_v46_contracts import check as check_v46
from v46_audit import validate_sources as validate_v46_sources
from v46_guard_suites import suites as v46_suites
check_v46(Path.cwd())
subprocess.run([sys.executable,"scripts/check_v46_proof_escapes.py"],check=True)
with tempfile.TemporaryDirectory(prefix="inflation-v46-additive-guards-") as tmp:
    output=Path(tmp)/"guards"
    args=[v for n in v46_suites(Path.cwd())[57:] for v in ["--suite",n]]
    subprocess.run([sys.executable,"scripts/guard_report.py","--root",str(Path.cwd()),"--output",str(output),*args],check=True)
    report=json.loads((output/"SUMMARY.json").read_text())
    if not report['passed'] or report['completed_suites']!=4:raise ValueError('All four certificate suites must pass')
    print('V46_ADDITIVE_GUARD_RESULT '+json.dumps({'passed':True,'completed_suites':4,'total_executions':report['total_executions']}),flush=True)
fixed = validate_v46_sources(Path.cwd())
from check_v47_contracts import check as check_v47
from v47_audit import validate_sources as validate_v47_sources
from v47_guard_suites import suites as v47_suites
check_v47(Path.cwd())
subprocess.run([sys.executable,"scripts/check_v47_proof_escapes.py"],check=True)
with tempfile.TemporaryDirectory(prefix="inflation-v47-additive-guards-") as tmp:
    output=Path(tmp)/"guards"
    args=[x for n in v47_suites(Path.cwd())[61:] for x in ["--suite",n]]
    subprocess.run([sys.executable,"scripts/guard_report.py","--root",str(Path.cwd()),
        "--output",str(output),*args],check=True)
    report=json.loads((output/"SUMMARY.json").read_text())
    if not report['passed'] or report['completed_suites']!=4:raise ValueError('All v47 suites must complete')
    print("V47_ADDITIVE_GUARD_RESULT "+json.dumps({'passed':True,'completed_suites':4,
        'total_executions':report['total_executions']}),flush=True)
fixed=validate_v47_sources(Path.cwd())
parts = ["import Mukanov\n"]
for name in ["Main.lean", "GeneratedClaimAudit.lean", "AxiomAudit.lean", "AxiomAuditV30.lean", "AxiomAuditV31.lean", "AxiomAuditV32.lean", "AxiomAuditV33.lean", "AxiomAuditV34.lean", "AxiomAuditV35.lean", "AxiomAuditV36.lean", "AxiomAuditV37.lean", "AxiomAuditV38.lean", "AxiomAuditV39.lean", "AxiomAuditV40.lean", "AxiomAuditV41.lean", "AxiomAuditV42.lean", "AxiomAuditV43.lean", "AxiomAuditV44.lean", "AxiomAuditV45.lean", "AxiomAuditV46.lean", "AxiomAuditV47.lean"]:
    parts.append("\n".join(line for line in Path(name).read_text().splitlines()
                            if not line.startswith("import ")))
Path("GeneratedReleaseAudit.lean").write_text("\n\n".join(parts) + "\n")
print(f"Prepared one combined name/claim/axiom audit: {len(old)} old + {len(v30)} v30 + {len(v31)} v31 + {len(new)} v32 + {len(fixed[4])} v33 + {len(fixed[5])} v34 + {len(fixed[6])} v35 + {len(fixed[7])} v36 + {len(fixed[8])} v37 + {len(fixed[9])} v38 + {len(fixed[10])} v39 + {len(fixed[11])} v40 + {len(fixed[12])} v41 + {len(fixed[13])} v42 + {len(fixed[14])} v43 + {len(fixed[15])} v44 + {len(fixed[16])} v45 + {len(fixed[17])} v46 + {len(fixed[18])} v47 targets")

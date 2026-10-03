#!/usr/bin/env python3
"""Local release verification with immutable source-input fingerprints."""
from pathlib import Path
import argparse, datetime, hashlib, json, subprocess, time

def source_inventory() -> dict[str,str]:
    paths=set(Path("Mukanov").rglob("*.lean")) | set(Path("scripts").glob("*.py")) | set(Path(".github/workflows").glob("*.yml"))
    paths |= {Path(s) for s in ["Mukanov.lean","Main.lean","AxiomAudit.lean","AxiomAuditV30.lean","AxiomAuditV31.lean","AxiomAuditV32.lean", "AxiomAuditV33.lean","AxiomAuditV34.lean","AxiomAuditV35.lean","AxiomAuditV36.lean","lakefile.toml","lake-manifest.json","lean-toolchain","paper/MANUSCRIPT_SHA256","paper/REFERENCES_SHA256","paper/AXIOM_TARGETS.json","paper/CLAIMS.yaml","paper/REVIEW_V16_ACCEPTANCE.json","paper/manuscript/main.tex","paper/manuscript/references.bib","paper/SOURCE_VERSIONS.json","paper/versions/drive-20260910-manuscript.tex","COVERAGE.md","FORMALIZATION_STATUS.md","CHANGELOG.md","README.md"]}
    paths |= set(Path("paper").glob("REVIEW_V*_ACCEPTANCE.json")) | set(Path("paper").glob("REVIEW_V*_RESPONSE.md"))
    paths |= set(Path("paper/history").glob("*.md")) | set(Path("paper/history").glob("*.json"))
    paths |= {p for p in Path("paper").rglob("*") if p.is_file() and p.suffix in {".tex", ".bib", ".json", ".md"}}
    return {str(p):hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(paths)}

def main() -> None:
    ap=argparse.ArgumentParser();ap.add_argument("--output",type=Path,default=Path("verification/review-v5-release"));args=ap.parse_args()
    out=args.output;out.mkdir(parents=True,exist_ok=True)
    before=source_inventory();results=[]
    tasks=[("imports",["python3","scripts/check_imports.py"]),
           ("proof-escapes",["python3","scripts/check_proof_escapes.py"]),
           ("audit-guard-tests",["python3","scripts/test_audit_guards.py"]),
           ("claim-guard-tests",["python3","scripts/test_claim_guards.py"]),
           ("coverage",["python3","scripts/check_coverage.py"]),
           ("source-versions",["python3","scripts/check_source_versions.py"]),
           ("source-version-guard-tests",["python3","scripts/test_source_version_guards.py"]),
           ("claims",["python3","scripts/check_claims.py"]),
           ("build",["lake","build"]),
           ("prepare-audit",["python3","scripts/prepare_release_audit.py"]),
           ("lean-audit",["lake","env","lean","GeneratedReleaseAudit.lean"]),
           ("axiom-check",["python3","scripts/check_axioms.py",str(out/"lean-audit.log")])]
    failed=False
    for name,cmd in tasks:
        print("START",name,flush=True);t=time.monotonic()
        with (out/(name+".log")).open("w") as stream:
            proc=subprocess.run(cmd,stdout=stream,stderr=subprocess.STDOUT,timeout=2400)
        result={"name":name,"command":cmd,"exit_code":proc.returncode,"elapsed_seconds":round(time.monotonic()-t,2)}
        results.append(result);print("DONE",result,flush=True)
        if proc.returncode:
            print((out/(name+".log")).read_text()[-16000:],flush=True);failed=True;break
    after=source_inventory()
    if before != after: failed=True;print("SOURCE INPUTS CHANGED DURING VERIFICATION",flush=True)
    manifest=json.loads(Path("lake-manifest.json").read_text())
    proof={"verified_at_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),
           "base_commit":subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip(),
           "lean_toolchain":Path("lean-toolchain").read_text().strip(),
           "mathlib_commit":next(p["rev"] for p in manifest["packages"] if p["name"]=="mathlib"),
           "manuscript_sha256":Path("paper/MANUSCRIPT_SHA256").read_text().strip(),
           "incremental_build":True,"source_inputs":before,"source_unchanged":before==after,
           "checks":results,"passed":not failed}
    (out/"RESULT.json").write_text(json.dumps(proof,indent=2)+"\n")
    raise SystemExit(1 if failed else 0)
if __name__=="__main__":main()

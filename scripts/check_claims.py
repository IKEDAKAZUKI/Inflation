#!/usr/bin/env python3
"""Check exact manuscript labels, status vocabulary and emitted Lean targets."""
from pathlib import Path
import collections
import hashlib
import json
import re
from audit_common import tex_code
from check_boundary_certificate import verify as verify_boundary_certificate
from check_hankel_certificate import verify as verify_hankel_certificate
from check_v21_contracts import verify as verify_v21_contracts
from check_v22_contracts import verify as verify_v22_contracts
from check_v23_contracts import verify as verify_v23_contracts
from check_v24_contracts import verify as verify_v24_contracts
from check_v25_contracts import verify as verify_v25_contracts
from check_v26_contracts import verify as verify_v26_contracts
from check_v27_contracts import verify as verify_v27_contracts
from check_v28_contracts import verify as verify_v28_contracts
from check_v29_contracts import verify as verify_v29_contracts

STATUSES = {"DERIVED", "ALGEBRAIC_CORE", "DEFINED", "SEMANTICALLY_CLOSED", "NUMERICAL_PENDING", "NUMERICAL_CERTIFIED", "PENDING"}
CATEGORIES = {"THEOREM", "PROPOSITION", "COROLLARY", "LEMMA", "PROSE_MATHEMATICAL", "NUMERICAL", "FIGURE"}
PREFIXES = {"thm": "THEOREM", "prop": "PROPOSITION", "cor": "COROLLARY", "lem": "LEMMA", "fig": "FIGURE"}

def validate(manifest: dict, raw: bytes, expected_sha: str) -> list[str]:
    if hashlib.sha256(raw).hexdigest() != expected_sha or manifest.get("manuscript_sha256") != expected_sha:
        raise ValueError("Claim registry/source SHA256 mismatch")
    claims = manifest.get("claims", [])
    ids = [c.get("id") for c in claims]
    if len(ids) != len(set(ids)): raise ValueError("Duplicate claim IDs")
    targets = set()
    for c in claims:
        if c.get("status") not in STATUSES: raise ValueError("Unknown status: " + repr(c))
        if c.get("category") not in CATEGORIES: raise ValueError("Unknown category: " + repr(c))
        if c["status"] in {"DERIVED", "ALGEBRAIC_CORE", "SEMANTICALLY_CLOSED", "NUMERICAL_CERTIFIED"} and not c.get("target"):
            raise ValueError("Closed/core claim lacks a Lean target: " + c["id"])
        if c.get("target"):
            if not re.fullmatch(r"Mukanov\.[\w.]+", c["target"]): raise ValueError("Malformed Lean target")
            targets.add(c["target"])
    tex = tex_code(raw.decode("utf-8"))
    for prefix, category in PREFIXES.items():
        source = set(re.findall(r"\\label\{" + prefix + r":[^}]+\}", tex))
        source = {s[7:-1] for s in source}
        registered = {c["id"] for c in claims if c["category"] == category}
        if source != registered:
            raise ValueError(f"{category} labels mismatch; missing={sorted(source-registered)}; extra={sorted(registered-source)}")
    return sorted(targets)

def main() -> None:
    verify_boundary_certificate()
    verify_hankel_certificate()
    verify_v21_contracts()
    verify_v22_contracts()
    verify_v23_contracts()
    verify_v24_contracts()
    verify_v25_contracts()
    verify_v26_contracts()
    verify_v27_contracts()
    verify_v28_contracts()
    verify_v29_contracts()
    manifest = json.loads(Path("paper/CLAIMS.yaml").read_text())
    raw = Path("paper/manuscript/main.tex").read_bytes()
    sha = Path("paper/MANUSCRIPT_SHA256").read_text().strip()
    try: targets = validate(manifest, raw, sha)
    except ValueError as exc: raise SystemExit(str(exc)) from exc
    # Lean resolves every name; string-substring matches are not evidence.
    Path("GeneratedClaimAudit.lean").write_text("import Mukanov\n\n" + "\n".join("#check " + n for n in targets) + "\n")
    counts = collections.Counter(c["category"] for c in manifest["claims"])
    print(f"claim registry OK: {len(manifest['claims'])} claims, categories={dict(counts)}, {len(targets)} targets")
if __name__ == "__main__": main()

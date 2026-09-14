#!/usr/bin/env python3
"""Require every project source to be reachable from the library root."""
from pathlib import Path
import json
from audit_common import imports

def main() -> None:
    files = {".".join(p.with_suffix("").parts): p for p in Path("Mukanov").rglob("*.lean")}
    files["Mukanov"] = Path("Mukanov.lean")
    seen, active = set(), set()
    def visit(name: str) -> None:
        if name in active: raise SystemExit("Import cycle at " + name)
        if name in seen: return
        if name not in files: raise SystemExit("Missing project import: " + name)
        active.add(name)
        for imp in imports(files[name]):
            if imp == "Mukanov" or imp.startswith("Mukanov."): visit(imp)
        active.remove(name); seen.add(name)
    visit("Mukanov")
    missing = sorted(set(files) - seen)
    if missing: raise SystemExit("Unbuilt project modules: " + ", ".join(missing))
    print(json.dumps({"module_count": len(seen), "all_reachable": True, "modules": sorted(seen)}, indent=2))
if __name__ == "__main__": main()

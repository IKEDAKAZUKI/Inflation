#!/usr/bin/env python3
"""Compile the manuscript and retain its scholarly PDF metadata."""
from __future__ import annotations

import hashlib
import json
import re
import shutil
import subprocess
import sys
import tempfile
from datetime import date
from pathlib import Path

import pymupdf as fitz

ROOT = Path(__file__).resolve().parent
SOURCE = (ROOT / "manuscript.tex").read_text()
TITLE = " ".join(re.search(r"\\title\{([^}]+)\}", SOURCE).group(1).split())
AUTHOR_NAMES = re.findall(r"\\author\{([^}]+)\}", SOURCE)
AUTHORS = " and ".join(AUTHOR_NAMES)


def page_links(page: fitz.Page) -> list[tuple]:
    return [
        (item.get("kind"), item.get("uri"), item.get("page"),
         tuple(item.get("from", ())), tuple(item.get("to", ())), item.get("zoom"))
        for item in page.get_links()
    ]


def normalize_pdf(source: Path, output: Path) -> None:
    """Keep title and author metadata and verify unchanged page content."""
    candidate = output.with_suffix(".building.pdf")
    with fitz.open(source) as document:
        if document.is_encrypted or document.embfile_count():
            raise ValueError("Expected an unencrypted manuscript without attached files")
        document.set_metadata({"title": TITLE, "author": AUTHORS})
        document.del_xml_metadata()
        info_type, info_ref = document.xref_get_key(-1, "Info")
        if info_type == "xref":
            document.update_object(
                int(info_ref.split()[0]),
                f"<< /Title {fitz.get_pdf_str(TITLE)} /Author {fitz.get_pdf_str(AUTHORS)} >>",
            )
        for xref in range(1, document.xref_length()):
            if document.xref_is_stream(xref):
                continue
            if not document.xref_object(xref).lstrip().startswith("<<"):
                continue
            keys = set(document.xref_get_keys(xref))
            for key in ("Creator", "Producer", "CreationDate", "ModDate",
                        "PTEX.Fullbanner", "PTEX.FileName", "PTEX.PageNumber", "Metadata"):
                if key in keys:
                    document.xref_set_key(xref, key, "null")
        document.save(candidate, garbage=4, deflate=True, clean=True, no_new_id=True)
    try:
        with fitz.open(source) as before, fitz.open(candidate) as after:
            if len(before) != len(after):
                raise ValueError("Page count changed")
            for number, (a, b) in enumerate(zip(before, after), 1):
                if a.rect != b.rect or a.get_text() != b.get_text() or page_links(a) != page_links(b):
                    raise ValueError(f"Text or hyperlinks changed on page {number}")
                pa = a.get_pixmap(matrix=fitz.Matrix(1.25, 1.25), alpha=False)
                pb = b.get_pixmap(matrix=fitz.Matrix(1.25, 1.25), alpha=False)
                if pa.samples != pb.samples:
                    raise ValueError(f"Rendered page changed on page {number}")
            if after.metadata.get("creator") or after.metadata.get("producer"):
                raise ValueError("Production metadata remains")
        candidate.replace(output)
    finally:
        candidate.unlink(missing_ok=True)


def run(command: list[str], directory: Path) -> str:
    result = subprocess.run(command, cwd=directory, text=True, errors="replace",
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
    if result.returncode:
        raise RuntimeError(f"Command failed: {' '.join(command)}\n{result.stdout[-12000:]}")
    return result.stdout


def refresh_source_manifest() -> None:
    """Record the current paper and its semantic proof references."""
    path = ROOT / "source.json"
    manifest = json.loads(path.read_text())
    pdf = ROOT / "manuscript.pdf"
    manifest.update(title=TITLE, authors=AUTHOR_NAMES, date=date.today().isoformat(),
                    pdf=pdf.name, sha256=hashlib.sha256(pdf.read_bytes()).hexdigest())
    with fitz.open(pdf) as document:
        manifest["pages"] = len(document)
    files = [ROOT / name for name in
             ("README.md", "build.py", "manuscript.tex", "manuscript.pdf", "references.bib")]
    files.extend(sorted((ROOT / "figures").glob("*.pdf")))
    manifest["sources"] = {
        str(item.relative_to(ROOT)): hashlib.sha256(item.read_bytes()).hexdigest()
        for item in files
    }
    path.write_text(json.dumps(manifest, indent=2) + "\n")


def main() -> None:
    latex = shutil.which("pdflatex")
    bibtex = shutil.which("bibtex.original") or shutil.which("bibtex")
    if not latex or not bibtex:
        raise RuntimeError("Install TeX Live with pdflatex, BibTeX, and revtex4-2")
    with tempfile.TemporaryDirectory(prefix="manuscript-build-") as tmp:
        work = Path(tmp)
        for filename in ("manuscript.tex", "references.bib"):
            shutil.copy2(ROOT / filename, work / filename)
        shutil.copytree(ROOT / "figures", work / "figures")
        command = [latex, "-interaction=nonstopmode", "-halt-on-error", "-file-line-error", "manuscript.tex"]
        run(command, work)
        run([bibtex, "manuscript"], work)
        for _ in range(4):
            log = run(command, work)
            if "Rerun to get cross-references right" not in log and "Label(s) may have changed" not in log:
                break
        for marker in ("There were undefined references", "multiply defined", r"Overfull \hbox",
                       "Float(s) lost", "A float is stuck"):
            if marker in log:
                raise RuntimeError(f"Resolve this LaTeX diagnostic: {marker}")
        if re.search(r"(?:Citation|Reference) .+ undefined", log):
            raise RuntimeError("Unresolved citation or cross-reference")
        normalize_pdf(work / "manuscript.pdf", ROOT / "manuscript.pdf")
    refresh_source_manifest()
    exporter = ROOT.parent / "scripts/export_figure.py"
    if exporter.is_file():
        run([sys.executable, str(exporter)], ROOT.parent)
    output = ROOT / "manuscript.pdf"
    with fitz.open(output) as document:
        print(f"{output.name}: {len(document)} pages")
    print("SHA-256:", hashlib.sha256(output.read_bytes()).hexdigest())


if __name__ == "__main__":
    main()

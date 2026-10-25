#!/usr/bin/env python3
"""Render the manuscript's vector feature-response figure for the README.

Use Python 3 with PyMuPDF 1.26.7. The rendering preserves the original curves,
labels, and panel arrangement. Source fingerprints are recorded beside the PNG.
"""
from pathlib import Path
import hashlib
import json
import pymupdf

ROOT = Path(__file__).resolve().parents[1]


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main() -> None:
    source = ROOT / "paper/figures/fig5_response.pdf"
    output = ROOT / "docs/figures"
    output.mkdir(parents=True, exist_ok=True)
    image = output / "modulation.png"
    with pymupdf.open(source) as document:
        if len(document) != 1:
            raise ValueError("Expected a one-page vector figure")
        document[0].get_pixmap(matrix=pymupdf.Matrix(2.5, 2.5), alpha=False).save(image)
    metadata = {
        "authors": ["Kazuki Ikeda", "Yaron Oz"],
        "source": str(source.relative_to(ROOT)),
        "source_sha256": digest(source),
        "manuscript_sha256": digest(ROOT / "paper/manuscript.pdf"),
        "image": image.name,
        "image_sha256": digest(image),
        "renderer": "PyMuPDF 1.26.7",
    }
    (output / "source.json").write_text(json.dumps(metadata, indent=2) + "\n")
    print(image.name, metadata["image_sha256"])


if __name__ == "__main__":
    main()

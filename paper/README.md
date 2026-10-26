# Manuscript

**No Unique Quantum-to-Classical Transition: Inflationary Perturbations as Quantum Channels**  
Kazuki Ikeda and Yaron Oz

`manuscript.pdf` is the compiled paper. The matching LaTeX source, bibliography,
and vector figures are in `manuscript.tex`, `references.bib`, and `figures/`.

Proposition 1, Theorems 1 and 2, the finite-energy criterion, and the analytic
response and finite-scale error bounds are accompanied by Lean 4 proofs.
The manuscript's Data availability statement identifies the verified source.

## Build

Install TeX Live with `revtex4-2` and BibTeX, and Python 3 with PyMuPDF.
From this directory run

```sh
python3 -m pip install pymupdf==1.26.7
python3 build.py
```

The build resolves references and citations in a temporary directory and
writes `manuscript.pdf`. Scholarly metadata contains the title and both authors.
The visible date is set in the LaTeX source.

For Overleaf, upload this directory's contents and select `manuscript.tex`
as the main document with the pdfLaTeX compiler.

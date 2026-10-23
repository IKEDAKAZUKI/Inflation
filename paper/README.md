# Manuscript

**No Unique Quantum-to-Classical Transition: Inflationary Perturbations as Quantum Channels**  
Kazuki Ikeda and Yaron Oz

`manuscript.pdf` is the compiled paper. `manuscript.tex`, `references.bib`, and
`figures/` contain its LaTeX source, bibliography, and vector figures.

Theorem 2 in Section III D states the constant-turn asymptotic modulation law.
Equation (71) gives the ordered ultraviolet and late-time limits. Appendix E
contains its proof and a separate bound for the two finite-scale corrections.
The numerical curves and data markers in the figures are retained.

## Build

Use TeX Live with `revtex4-2`, BibTeX, and Python 3 with PyMuPDF 1.26.7.
From this directory run

```sh
python3 -m pip install pymupdf==1.26.7
python3 build.py
```

The build resolves citations and cross-references in a temporary directory.
It retains the paper title, both authors, visible manuscript date, page content,
and hyperlinks. The PDF metadata contains the title and authors.

For Overleaf, upload the contents of this directory and select `manuscript.tex`
as the main document with the pdfLaTeX compiler.

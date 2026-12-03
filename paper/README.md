# Manuscript

**Quantum Memory and Classicality during Inflation**  
Kazuki Ikeda and Yaron Oz

[`manuscript.pdf`](manuscript.pdf) is the compiled paper. The matching LaTeX source, bibliography, and vector figures are in `manuscript.tex`, `references.bib`, and `figures/`.

The [theorem guide](../docs/Theorems.md) describes the Lean proofs of Gaussian-channel criteria, ultraviolet limits, and the asymptotic modulation law. The [numerical methods](../docs/Numerics.md) give commands, parameter choices, and data for the finite-scale and finite-turn calculations.

## Build

Install TeX Live with REVTeX 4.2, BibTeX, and Python 3 with PyMuPDF. From this directory run

```sh
python3 build.py
```

The script compiles in a temporary directory, checks references and citations, and writes `manuscript.pdf`. It reads the title and authors from the TeX source and refreshes `source.json`. Within the complete repository, it also refreshes the README figure and its metadata.

For Overleaf, upload this directory's contents, select `manuscript.tex` as the main document, and use the pdfLaTeX compiler.

## Source correspondence

[`source.json`](source.json) records source checksums and links mathematical topics to LaTeX labels and Lean declarations. The guides use topic names so that their references remain meaningful when the manuscript is reorganized.

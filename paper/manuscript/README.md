# Manuscript provenance

The canonical formalization input supplied for this revision has SHA-256 `1b9fa81649b3823ca70ec3594360074f25dc40699ba4369c2700b69f47fd7521` and contains 179 distinct `eq:` labels.

The exact `main.tex` snapshot is committed as `paper/manuscript/main.tex.gz`. CI decompresses that snapshot, verifies its SHA-256 against `paper/MANUSCRIPT_SHA256`, extracts `eq:` labels directly from the manuscript, and then checks both the generated registry and `COVERAGE.md` against that source. Thus `paper/equation_labels.generated.tex` is a reproducible by-product, not an independently maintained source of truth.

The compressed snapshot is used only to keep the repository lightweight; its decompressed bytes are exactly the supplied `main.tex` revision.

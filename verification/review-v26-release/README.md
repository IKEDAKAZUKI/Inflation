# v26 release evidence

`RESULT.json` is emitted only by `scripts/verify_release.py`. A successful
release requires `passed=true`, `source_unchanged=true`, and exit code zero
at every recorded stage. Raw per-stage logs are kept alongside the result.

`base_commit` records the starting Git HEAD while the new proof sources were
still uncommitted. It is NOT a claim that the old commit contains v26. The
`source_inputs` map records the exact newly verified bytes, including the
new source contracts, full target list, manuscript/version sources and guards.
After committing, compare those bytes with the actual published Git blobs:

```
python3 scripts/verify_git_inputs.py \
  --result verification/review-v26-release/RESULT.json --revision HEAD
```

The output must give the exact published commit, no mismatches and
`all_git_blobs_match=true`. That comparison is reported with the PR's exact
head rather than creating a second proof commit merely to insert its own SHA.

Local compilation is a full incremental library build with existing project
and mathlib caches, not a project-clean or dependency-cold rebuild. The
separate exact-head hosted outcome is recorded on PR #3. Earlier v25 hosted
run #35 is not evidence for v26. Review-source fingerprints are in
`review_source_provenance.json`; external v17 algebra checks are not counted
as new Lean proofs. Counts in the acceptance matrix describe verification
scope, never a percentage of the manuscript completed.

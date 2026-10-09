# Verification

The package uses Lean 4.33.1 and the Mathlib revision fixed in
`lake-manifest.json`. The standard verification commands are

```sh
lake exe cache get
lake build
python3 scripts/verify.py
```

The library contains 333 Lean modules, including the `Inflation` entry.
Three test modules provide independently stated theorem specifications,
boundary regressions, and transitive axiom inspection. The complete
specifications cover the main theorems, their channel and ultraviolet
prerequisites, and both forms of the spectral finite-energy criterion.

The verification script checks 44 mathematical interfaces and 55 named
axiom targets. The independent Lean propositions retain the full hypotheses
and quantifiers. The regression checks include the equality boundary of the
response determinant, nonzero rank-one responses, exact tail definitions,
the independently specified BD boundary, and separate preparation and
environment data.

For a clean validation, project object files are absent before the build.
A cache matching the pinned external dependencies can be reused. The package
contains no project object files, dependency caches, or recorded development
environments. The commands work from the extracted source distribution.

Axiom inspection follows the dependencies of imported proofs. The permitted
axioms are `Classical.choice`, `Quot.sound`, and `propext`. Validation uses the
pinned Lean kernel. No additional kernel implementation is required by this
procedure.

Detailed logs produced by the script are written to the ignored
`.verification/` directory. They are not part of the source distribution.

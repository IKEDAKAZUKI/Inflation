# Response to the September 15 review

The requested source and the later canonical aligned source are both preserved.
Their hash/label correspondence is tested by `scripts/check_source_versions.py`.
This release does not silently replace one manuscript with the other.

| Review request | Implementation | Boundary |
|---|---|---|
| Repair phase separation | `Persistent/PhaseSeparation` | Determinant gap, not raw matrix convergence |
| Repair actual interaction kernel | `MS/InteractionKernel` | Identity holds without imposing positive r |
| Construct conditional tail | `Analysis/ConditionalPrimitive`; `MS/OscillatoryTail` | No absolute-integrability assumption on oscillatory K |
| Build concrete UV instance | `MS/UVInstance`, `UVHypotheses`, `KernelRegularity` | Fixed-parameter majorants, not equality with supremum tails |
| Realify independent BD modes | `MS/PositiveFrequency`, `PositiveFrequencyCovariance` | Boundary specification has an independent existence proof |
| Bind the same actual flow | `MS/ModelConstruction` | Canonical F and raw W solve actual MS equations on the tail |
| Produce actual preparation limits | `MS/ModelBoundary` | Finite final scale and distinct determinant limits are conclusions |
| Derive raw BD tail | `MS/BDTail` | Fixed-parameter inverse-scale covariance estimate |
| Connect QSI stationary dynamics | `QSI/StationaryDynamics`, `Relaxation`, `StationaryPhysical` | Diffusion-defect PSD is input; stationary uncertainty is derived |

The eight original `.lean.txt` snapshots remain in the research archive only as
historical evidence. The repaired descendants and new model-binding modules are
part of the root import graph, independent specifications and axiom manifest.
The original source work directories on the user's computer were not modified.

## Remaining obligations

The full BD proposition and general Theorem 2 are not marked complete merely by
solving the concrete tail-domain problem. All-positive-scale concrete-model
continuation, locally-integrable/absolutely-continuous generality and uniformity
on compact parameter sets remain separate. The leading oscillatory integral
term with inverse-square remainder is also separately tracked.

QSI still requires the Hankel/Wronskian diffusion instance, EB crossing
existence/uniqueness, actual joint Gaussian laws and genuine Wasserstein
couplings. Bounds and true discrepancies remain distinct.

Paper-wide work remains for normal bosonic states/channels, POVMs, arbitrary
reference-system separability, trace norms, finite-turn action/metric derivations,
global-completion jets, validated ODE certificates and numerical/figure claims.
Mixed environmental marginals are not replaced by pure vacuum preparations.

## Verification and cost control

All promoted modules must pass the root-reachability and proof-escape gates.
The fixed axiom manifest includes the new theorems and independent specifications.
The release keeps both negative-test suites and the full source/claim registries.
Compilation and exact-head CI are verification evidence, not a completion fraction.

Ordinary pushes do not launch CI. A final integrated run can be dispatched after
local module repairs; small proof edits are not dispatched individually.
The workflow retains its 20-minute cap and exact-head checkout. Mathlib's official
precompiled cache is used; this is not a rebuild of all mathlib source dependencies.

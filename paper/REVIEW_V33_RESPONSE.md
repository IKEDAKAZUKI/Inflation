# Review v33 implementation response

## Published baseline and verification boundary

The live formalization branch was read at `6526db61545b55b0cbff8261787e320f4790dfc5`,
with tree `3057800e53efc645731e7829cf4ade580c6e7a58`. Exact-head Lean verification
#41, run `36514221054`, succeeded for that v32 baseline. Its import and integration
were already complete. They were not requested again.

This update is a local v33 candidate. The current connector exposes read operations,
and the authorized desktop was offline. No remote mathematical update or new-head
hosted integration has been performed. The export includes an incremental Git bundle,
a patch, and a guarded application script. The receipt distinguishes these facts
from successful local elaboration. No new Actions were requested and no monetary
billing data was accessed.

## Constructed source state and its characteristic

For `0 <= lambda < 1`, let `w = 1-lambda^2` and retain the original vector

```
psi_lambda = sqrt(w) sum_m lambda^m |m,m>.
```

The source-facing coherent kernel is proved directly from its summable Schmidt
series. The same vector is reconstructed by the Hilbert-valued integral

```
psi_lambda = sqrt(w)/pi integral_C exp(-|z|^2) e(z) tensor e(lambda conjugate(z)) dz.
```

The integrand's norm is exactly `exp(-w |z|^2/2)`, giving an integrable majorant
before the integral is evaluated. The scalar complex Gaussian integral then gives

```
<psi_lambda, (D(a) tensor D(b)) psi_lambda>
 = exp(-(1+lambda^2)(|a|^2+|b|^2)/(2w)
       +lambda(a b+conjugate(a) conjugate(b))/w).
```

`source_tmsv_joint_characteristic` applies this identity to the literal original
`sourceTMSV n hn` with the established Weyl amplitude and trace order. Gaussianity,
finite moments, and covariance are not premises of this evaluation.

## Actual active Gaussian unitary

Set `c=1/sqrt(w)` and

```
B_plus(a,b) = (c(a+lambda conjugate(b)), c(b+lambda conjugate(a))).
```

The target coherent family consists of actual displaced copies of `psi_lambda`.
Its Gram law follows from the preceding evaluated characteristic, and its totality
follows from the existing joint trace-class injectivity. In detail, a vector
orthogonal to the joint displacement orbit gives a rank-one trace-class operator
with zero joint characteristic. Injectivity makes that rank-one operator zero.
The nonzero norm of `psi_lambda` then makes the orthogonal vector zero.

Finite coherent synthesis, its proved norm preservation, continuous extension,
and the closed isometry range construct `twoModeSqueezing`. The existence theorem
returns an actual Hilbert unitary, with

```
U_lambda |0,0> = psi_lambda
U_lambda* (D(a) tensor D(b)) U_lambda
  = D(c(a-lambda conjugate(b))) tensor D(c(b-lambda conjugate(a))).
```

The latter is an equality of bounded operators on the full original Hilbert space.
It implies the characteristic action on arbitrary complex trace-class inputs.
All reference amplifications are supplied by the existing isometry-channel
construction. The source-preparation specification proves equality with the old
source density and then returns its already established finite energy and actual
covariance. That specification concerns the joint state prepared from vacuum.

## Actual reduced channel

`squeezingDilation` uses the constructed unitary with any actual environmental
density through the existing insertion and partial trace. Its observable action
is derived from the proved unitary action. The environmental density is retained
as the supplied density, with its actual characteristic function.

The vacuum specialization constructs `vacuumAmplifier` as an actual all-reference
channel. For every complex trace-class input T,

```
Tr[vacuumAmplifier_lambda(T) W(xi)]
 = exp(-(c lambda)^2 ||xi||^2/4) Tr[T W(c xi)].
```

The same channel's `sourceTMSVOutput` has the closed joint characteristic obtained
by multiplying this factor with the evaluated original TMSV characteristic at
`(c xi,zeta)`. No newly defined characteristic-only replacement map is used.

## Preserved scope and unfinished tasks

This constructs a specific active Gaussian family. General symplectic Gaussian
implementers, the original MS reference evolution and retained entropy marginal,
and the original QSI maps remain open. The original conditional theorem
`actual_positive_pt_implies_gaussian_threshold` remains byte-identical, including
its general output finite-energy and covariance premises `he` and `hV`.

The prepared joint source's finite-energy/covariance theorem does not discharge
these reduced-output obligations. The amplifier is not substituted for the
original models. The manuscript, preparations, positive `h_S` conventions,
physical time, and singular rank-one response strata are unchanged.

Normalized measure-and-prepare with a genuine quadrature PVM at zero measurement
noise, equality to the same original channel, all-reference EB sufficiency,
exact-zero/EB sets and extended-infimum clocks, quantitative Williamson
negativity, maximal generator domains, integer Hankel, full finite-turn geometry
and jets, and the original validated ODE/root/purity/numerical/figure certificates
remain explicit. `full_paper_complete` remains false.

## Additive verification

Ten new modules contain seven independently stated source-facing propositions
and 103 fixed new audit declarations. Every one of the prior 2,282 targets remains
mandatory. The full integration program now requires 2,385 targets across five
generations. The prior 494 guard executions remain in the same suites and 98
additive mutation tests check the fifth audit block and its source scope.
Counts include definitions and lemmas and are not completion percentages.

The frozen v32 receipt protects 434 of its 441 source inputs. Only the same seven
integration/documentation files can change. The production workflow, toolchain,
nine dependency pins, all old mathematics, and original manuscript remain
byte-identical. Both original audit validator functions remain unchanged.

Development combined-file elaboration is recorded separately. Final targeted
verification freshly compiles the original new modules in dependency order and
runs the new fixed-target dependency audit. It requires all static guards and
independent specifications. It reuses the pinned dependency environment and is
not labeled a full project rebuild or a new-head hosted run. A separate full
build and all-2,385-target integration are still required before publishing an
integration-success status for v33. `#print axioms` checks axiom dependencies
rather than independently replaying every imported proof term.

```
python3 scripts/verify_v33_targeted.py --reuse-built-dependencies --output verification/review-v33-recheck
python3 scripts/verify_release.py --output verification/review-v33-full
```

Each execution must use a fresh receipt directory. Inspect an actual failure
before repeating a run. The bounded production workflow and all audit targets
remain enabled.

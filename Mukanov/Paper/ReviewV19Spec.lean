import Mukanov.QSI.SourceBridgesV19
import Mukanov.QSI.CoincidentSource
import Mukanov.QSI.FiniteSourceCompatibility
import Mukanov.QSI.FiniteAccuracy

/-! Independent source-facing contracts. A successful build of these types
must not be interpreted as a proof of the outstanding actual Hankel inputs or
all-reference operator EB semantics. No final covariance invertibility is assumed.
-/
namespace Mukanov.PaperSpecV19
open MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-- Genuine scalar transport, including zero marginal variances. -/
def ScalarGaussianIdentity : Prop := ∀ (m n : ℝ) (v w : NNReal),
  (wasserstein2Sq (gaussianReal m v) (gaussianReal n w)).toReal =
    (m-n)^2+(Real.sqrt v-Real.sqrt w)^2

theorem scalarGaussianIdentity_checked : ScalarGaussianIdentity := gaussianReal_wasserstein_exact

def BivariateBuresIdentity : Prop := ∀ (m n : EuclideanSpace ℝ Quad) (C D : Mat2),
  C.PosSemidef → D.PosSemidef →
  (wasserstein2Sq (multivariateGaussian m C) (multivariateGaussian n D)).toReal =
    ‖m-n‖^2+Matrix.trace (C+D-(2:ℝ) • CFC.sqrt (CFC.sqrt D*C*CFC.sqrt D))

theorem bivariateBuresIdentity_checked : BivariateBuresIdentity := by
  intro m n C D hC hD
  exact gaussian_bures_two m n hC hD

/-- Duplication is tested for all scalar laws, not only nonsingular Gaussians. -/
def DiagonalTransportIdentity : Prop := ∀ μ ν : Measure ℝ,
  wasserstein2Sq (μ.map diagonalObservation) (ν.map diagonalObservation)=2*wasserstein2Sq μ ν

theorem diagonalTransportIdentity_checked : DiagonalTransportIdentity := wasserstein2Sq_diagonal

def SourceCoincidentNormalization : Prop := ∀ (mu a b c u V : ℝ)
  (d : EuclideanSpace ℝ Quad) (C : Mat2), 0 ≤ u → 0 < V → C.PosSemidef →
  (qsiDiffusionMatrix a b c).PosSemidef →
  qsiTwoTimeDistance mu a b c V u u d C=qsiOneTimeDistance mu a b c V u d C

theorem sourceCoincidentNormalization_checked : SourceCoincidentNormalization := by
  intro mu a b c u V d C hu hV hC hD
  exact qsi_normalized_distances_coincident mu a b c hu hV d hC hD

/-- The finite rational certificate supplies all six existing structure
fields on this box. Actual special-function membership remains a separate input. -/
def NormalizedBoxCertificate : Prop := ∀ s q : ℝ,
  RationalBound (46579622/100000) (46579623/100000) s →
  RationalBound (-10956191/1000000) (-10956190/1000000) q →
  QSIReviewFixedTimeBounds (3*s) (3*q) (3*(q^2+1/4)/s)

theorem normalizedBoxCertificate_checked : NormalizedBoxCertificate := qsiBoundaryFixedTimeBounds

/-- No arbitrary nearby normalized diffusion is substituted for the given
source amplitudes: signed normalization and the two actual moments are used. -/
def SignedShellCertificate : Prop := ∀ phi pi : ℂ,
  (star phi*pi).im=(-1/2:ℝ) →
  RationalBound (46579622/100000) (46579623/100000) (Complex.normSq phi) →
  RationalBound (-10956191/1000000) (-10956190/1000000) (star phi*pi).re →
  QSIReviewFixedTimeBounds (qsiShellQQ phi) (qsiShellQP phi pi) (qsiShellPP pi)

theorem signedShellCertificate_checked : SignedShellCertificate := by
  intro phi pi hW hs hq
  exact qsiSignedShell_fixedTimeBounds hW hs hq

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Arbitrary, potentially non-Gaussian original couplings are replaced by
a Gaussian with the same covariance and cost, in every finite dimension. -/
def GaussianReplacement : Prop := ∀ (m n : EuclideanSpace ℝ ι) (C D : Matrix ι ι ℝ),
  C.PosSemidef → D.PosSemidef →
  ∀ c : ProbabilityCoupling (multivariateGaussian m C) (multivariateGaussian n D),
  ∃ r : ProbabilityCoupling (multivariateGaussian m C) (multivariateGaussian n D),
    IsGaussian r.joint ∧ quadraticCouplingCost r=quadraticCouplingCost c ∧
    observationCovariance r.joint couplingObservation=observationCovariance c.joint couplingObservation

theorem gaussianReplacement_checked : GaussianReplacement (ι := ι) := by
  intro m n C D hC hD c
  exact ⟨gaussianCouplingReplacement hC hD c,inferInstance,
    gaussianCouplingReplacement_cost hC hD c,gaussianCouplingReplacement_covariance hC hD c⟩

/-- The literal stacked-operator-norm certificate covers all three source
protocols and arbitrary finite observation families, with causal noise. -/
def FiniteProtocolCertificate : Prop := ∀ (mu : ℝ) (p : QSIProtocol3) (times : ι → ℝ)
  (T n : ℝ) (d : EuclideanSpace ℝ Quad) (C D : Mat2),
  (∀ i, times i ∈ Icc 0 T) → QSIInputAdmissible n d C → D.PosSemidef →
  (wasserstein2Sq (qsiFiniteFieldLaw mu p times T d C D 0)
    (qsiFiniteFieldLaw mu p times T d C D 1)).toReal ≤
    (2*n+1)*‖observationMatrixCLM (comparisonResponse (qsiFiniteResponse mu p times))‖^2+
      ∑ i, qsiProtocolNoiseError mu p D (times i)

theorem finiteProtocolCertificate_checked : FiniteProtocolCertificate (ι := ι) := by
  intro mu p times T n d C D ht hin hD
  exact qsi_finite_protocol_transport mu p times ht hin hD

/-- The general construction preserves the old exact source two-time law,
including the boundary u=0 or h=0. -/
def SourceTwoTimeCompatibility : Prop := ∀ (mu u h : ℝ) (d : EuclideanSpace ℝ Quad)
  (C D : Mat2) (side : Quad), 0 ≤ u → 0 ≤ h →
  qsiFiniteFieldLaw mu .slow (qsiObservationTime u h) (u+h) d C D side=
    qsiTwoTimeFieldLaw mu u h d C D side

theorem sourceTwoTimeCompatibility_checked : SourceTwoTimeCompatibility := by
  intro mu u h d C D side hu hh
  exact qsiFiniteFieldLaw_slow_twoTime mu hu hh d C D side

end Mukanov.PaperSpecV19

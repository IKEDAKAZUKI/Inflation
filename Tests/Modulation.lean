import Inflation

/-! Independent full-type specifications for the asymptotic modulation proof.
These cover component results, the ordered limit under connection hypotheses,
and the complete modulation statement. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace InflationModulationTests
open Inflation Inflation.Features Inflation.Modulation MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator ComplexOrder NNReal

def RowFormulaSpec : Prop :=
  ∀ (w : Row4),
    rowInvariant w=Real.sqrt
      ((rowSq (systemRow w)-rowSq (environmentRow w))^2+
        4*(rowDot (systemRow w) (environmentRow w))^2)/rowMass w

theorem rowFormula_checked : RowFormulaSpec :=
  @Inflation.Modulation.rowInvariant_formula

def RowGramSpec : Prop :=
  ∀ (w : Row4) (_hw : w ≠ 0),
    (rowInvariant w)^2=1-4*(rowDet w)^2/(rowMass w)^2

theorem rowGram_checked : RowGramSpec :=
  @Inflation.Modulation.rowInvariant_gram

def ScaleInvariantSpec : Prop :=
  ∀ (w : Row4) (_hw : w ≠ 0) (c : ℝ) (_hc : c ≠ 0),
    rowInvariant (c • w)=rowInvariant w

theorem scaleInvariant_checked : ScaleInvariantSpec :=
  @Inflation.Modulation.rowInvariant_scale

def InvariantBoundsSpec : Prop :=
  ∀ (w : Row4) (_hw : w ≠ 0),
    0≤rowInvariant w ∧ rowInvariant w≤1

theorem invariantBounds_checked : InvariantBoundsSpec :=
  @Inflation.Modulation.rowInvariant_bounds

def OriginalAdjointSpec : Prop :=
  ∀ (x r m a b c d : ℝ),
    adjointAction x r m (packRow a b c d)=
      packRow (a/x-b) (a-b/x+r*d/x)
        (-r*a/x+c/x-(1+physicalMassSq r m/x^2)*d) (c-d/x)

theorem originalAdjoint_checked : OriginalAdjointSpec :=
  @Inflation.Modulation.original_adjoint_coordinates

def ActualAdjointDerivativeSpec : Prop :=
  ∀ (a a1 d d1 : ℝ → ℝ) (x r m a2 d2 : ℝ) (_hx : x ≠ 0)
    (_ha : HasDerivAt a (a1 x) x) (_ha1 : HasDerivAt a1 a2 x)
    (_hd : HasDerivAt d (d1 x) x) (_hd1 : HasDerivAt d1 d2 x)
    (_haODE : a2+a x+r/x*d x=0)
    (_hdODE : d2+(1+(physicalMassSq r m-2)/x^2)*d x+r/x*a x=0),
    HasDerivAt (fun t => packRow (a t) (a t/t-a1 t) (d1 t+d t/t) (d t))
      (adjointAction x r m (packRow (a x) (a x/x-a1 x) (d1 x+d x/x) (d x))) x

theorem actualAdjointDerivative_checked : ActualAdjointDerivativeSpec :=
  @Inflation.Modulation.reconstructed_adjoint_hasDerivAt

def ConservedPairingSpec : Prop :=
  ∀ (w v : ℝ → Phase → ℝ) (r m : ℝ)
    (_hw : ∀ x>0,HasDerivAt w (adjointAction x r m (w x)) x)
    (_hv : ∀ x>0,HasDerivAt v ((msGenerator x r (physicalMassSq r m)).mulVec (v x)) x)
    (x y : ℝ) (_hx : 0<x) (_hy : 0<y),
    rowPairing (w x) (v x)=rowPairing (w y) (v y)

theorem conservedPairing_checked : ConservedPairingSpec :=
  @Inflation.Modulation.adjoint_pairing_constant

def FourthEquationSpec : Prop :=
  ∀ (x r m a a1 a2 a3 a4 : ℝ)
    (_hx : x ≠ 0) (_hr : r ≠ 0),
    (-(2*(a3+a1)+x*(a4+a2))/r)+
      (1+(physicalMassSq r m-2)/x^2)*(-x*(a2+a)/r)+r/x*a=
        -curvatureFourth x r m a a1 a2 a3 a4/(r*x)

theorem fourthEquation_checked : FourthEquationSpec :=
  @Inflation.Modulation.curvature_fourth_elimination

def IndicialFactorSpec : Prop :=
  ∀ (r m n : ℝ),
    n*(n-1)*(n-2)*(n-3)+2*n*(n-1)*(n-2)+
      (physicalMassSq r m-2)*n*(n-1)=indicial r m n

theorem indicialFactor_checked : IndicialFactorSpec :=
  @Inflation.Modulation.indicial_factorization

def OddCoefficientUniquenessSpec : Prop :=
  ∀ (r m : ℝ) (_hr : r ≠ 0)
    (a b : ℕ → ℝ) (_ha : OddAdjointRecurrence r m a) (_hb : OddAdjointRecurrence r m b)
    (_h0 : a 0=b 0),
    a=b

theorem oddCoefficientUniqueness_checked : OddCoefficientUniquenessSpec :=
  @Inflation.Modulation.odd_coefficients_unique

def NonzeroOddNormalizationSpec : Prop :=
  ∀ (r m : ℝ) (_hr : r ≠ 0) (a : ℕ → ℝ)
    (_ha : OddAdjointRecurrence r m a) (_ha0 : ∃ k,a k ≠ 0),
    a 0 ≠ 0

theorem nonzeroOddNormalization_checked : NonzeroOddNormalizationSpec :=
  @Inflation.Modulation.odd_linear_coefficient_nonzero

def EndpointIndicesSpec : Prop :=
  ∀ (r : ℝ),
    4*(Complex.I*(r : ℂ)/2)^2+(r : ℂ)^2=0 ∧
    4*(-Complex.I*(r : ℂ)/2)^2+(r : ℂ)^2=0

theorem endpointIndices_checked : EndpointIndicesSpec :=
  @Inflation.Modulation.endpoint_indices

def EndpointNonresonanceSpec : Prop :=
  ∀ (r : ℝ) (_hr : r ≠ 0) (n : ℤ),
    Complex.I*(r : ℂ)/2-(-Complex.I*(r : ℂ)/2) ≠ (n : ℂ)

theorem endpointNonresonance_checked : EndpointNonresonanceSpec :=
  @Inflation.Modulation.endpoint_indices_nonresonant

def FourierKernelSpec : Prop :=
  ∀ (r m x xi : ℝ),
    legendreFourierKernel r m x xi=
      -(x : ℂ)^2*(xi : ℂ)^4+6*Complex.I*x*(xi : ℂ)^3+
      ((physicalMassSq r m : ℝ)+2*(x : ℂ)^2+4)*(xi : ℂ)^2-
      6*Complex.I*x*xi-(m : ℂ)^2-(x : ℂ)^2

theorem fourierKernel_checked : FourierKernelSpec :=
  @Inflation.Modulation.fourier_kernel_polynomial

def FourierMomentDerivativeSpec : Prop :=
  ∀ (h : ℝ → ℂ) (_hh : Integrable h endpointMeasure)
    (n : ℕ) (x : ℝ),
    HasDerivAt (fourierMoment h n) (fourierMoment h (n+1) x) x

theorem fourierMomentDerivative_checked : FourierMomentDerivativeSpec :=
  @Inflation.Modulation.fourier_moment_hasDerivAt

def SourceSineTransformSpec : Prop :=
  ∀ (h : ℝ → ℝ) (_hh : Integrable h endpointMeasure) (x : ℝ),
    sineTransform h x=(fourierMoment (fun xi => (h xi : ℂ)) 0 x).im

theorem sourceSineTransform_checked : SourceSineTransformSpec :=
  @Inflation.Modulation.sineTransform_eq_fourier_im

def LateGeneratorSpec : Prop :=
  ∀ (r m x : ℝ) (_hx : x ≠ 0),
    x • (lateScalingDerivative x+lateScaling x*msGenerator x r (physicalMassSq r m))=
      (lateResidue r m+x^2 • latePerturbation)*lateScaling x

theorem lateGenerator_checked : LateGeneratorSpec :=
  @Inflation.Modulation.original_late_rescaling

def ActualCharacteristicSpec : Prop :=
  ∀ (r m : ℝ) (z : ℂ),
    Matrix.det (z • (1 : Matrix (Fin 4) (Fin 4) ℂ)-(residueFour r m).map Complex.ofReal)=
      z*(z-3)*(z^2-3*z+(physicalMassSq r m : ℝ))

theorem actualCharacteristic_checked : ActualCharacteristicSpec :=
  @Inflation.Modulation.residue_characteristic

def StableRootsSpec : Prop :=
  ∀ (M : ℝ) (_hM : 0<M) (z : ℂ)
    (_hz : z^2-3*z+(M : ℂ)=0),
    0<z.re

theorem stableRoots_checked : StableRootsSpec :=
  @Inflation.Modulation.stable_quadratic_root

def PositiveGapSpec : Prop :=
  ∀ (r m : ℝ) (_hr : r ≠ 0),
    0<decayGap r m ∧ decayGap r m≤3/2

theorem positiveGap_checked : PositiveGapSpec :=
  @Inflation.Modulation.decayGap_bounds

def PrincipalRootGapSpec : Prop :=
  ∀ (r m : ℝ),
    decayGap r m=3/2-(Complex.sqrt ((9/4-physicalMassSq r m : ℝ) : ℂ)).re

theorem principalRootGap_checked : PrincipalRootGapSpec :=
  @Inflation.Modulation.decayGap_principal_square_root

def GammaRatioSpec : Prop :=
  ∀ (c : ℂ) (r : ℝ) (_hc : c ≠ 0) (_hr : r ≠ 0),
    ‖connectionMinus c r‖/‖connectionPlus c r‖=Real.exp (Real.pi*r/2)

theorem gammaRatio_checked : GammaRatioSpec :=
  @Inflation.Modulation.connection_ratio

def CoulombMassSpec : Prop :=
  ∀ (P Q phiPlus phiMinus : ℝ),
    rowMass (coulombRow P Q phiPlus phiMinus)=8*(P^2+Q^2)

theorem coulombMass_checked : CoulombMassSpec :=
  @Inflation.Modulation.coulomb_row_mass

def CoulombDeterminantSpec : Prop :=
  ∀ (P Q phiPlus phiMinus : ℝ),
    rowDet (coulombRow P Q phiPlus phiMinus)=4*(P^2-Q^2)

theorem coulombDeterminant_checked : CoulombDeterminantSpec :=
  @Inflation.Modulation.coulomb_row_det

def NormalizedSechSpec : Prop :=
  ∀ (c : ℂ) (r N phiPlus phiMinus : ℝ)
    (_hc : c ≠ 0) (_hr : r ≠ 0) (_hN : N ≠ 0),
    rowInvariant (N⁻¹ • coulombRow ‖connectionPlus c r‖ ‖connectionMinus c r‖ phiPlus phiMinus)=
      sech (Real.pi*|r|/2)

theorem normalizedSech_checked : NormalizedSechSpec :=
  @Inflation.Modulation.normalized_connection_row_invariant

def InvariantLipschitzSpec : Prop :=
  ∀ (w : Row4) (_hw : w ≠ 0),
    ∃ K : ℝ≥0,∃ s ∈ 𝓝 w,LipschitzOnWith K rowInvariant s

theorem invariantLipschitz_checked : InvariantLipschitzSpec :=
  @Inflation.Modulation.rowInvariant_locally_lipschitz

def TwoScaleTransferSpec : Prop :=
  ∀ (L : Row4) (_hL : L ≠ 0),
    ∃ C epsilon : ℝ,0≤C ∧ 0<epsilon ∧
    ∀ (w : Row4) (eUV eLate : ℝ),
      ‖w-L‖≤eUV+eLate → eUV+eLate<epsilon →
      |rowInvariant w-rowInvariant L|≤C*eUV+C*eLate

theorem twoScaleTransfer_checked : TwoScaleTransferSpec :=
  @Inflation.Modulation.two_scale_error_transfer

def ActualPhysicalExistenceSpec : Prop :=
  ∀ (r m : ℝ) (_hr : r ≠ 0),
    ∃ W : ℝ → Mat4,NormalizedPhysicalFlow r m W

theorem actualPhysicalExistence_checked : ActualPhysicalExistenceSpec :=
  @Inflation.Modulation.normalized_physical_flow_exists

def UnconditionalInnerLimitSpec : Prop :=
  ∀ (r m : ℝ) (_hr : r ≠ 0),
    ∃ W : ℝ → Mat4,NormalizedPhysicalFlow r m W ∧
      ∀ ell>0,Tendsto (relativeResponse W ell) atTop (𝓝 (rowInvariant (observeRow (W ell))))

theorem unconditionalInnerLimit_checked : UnconditionalInnerLimitSpec :=
  @Inflation.Modulation.physical_preparation_limit_exists

def IndependentRawPropagatorSpec : Prop :=
  ∀ (r m : ℝ) {W : ℝ → Mat4}
    (_hW : NormalizedPhysicalFlow r m W) (S : ℝ → ℝ → Mat4)
    (_hS : RawPropagatorBoundary (fun x => msGenerator x r (physicalMassSq r m)) S),
    ∀ x>0,∀ t>0,S x t=fundamentalFlow W x t

theorem independentRawPropagator_checked : IndependentRawPropagatorSpec :=
  @Inflation.Modulation.physical_propagator_unique

def ActualDualLimitSpec : Prop :=
  ∀ (d : UVKernelData) (W : ℝ → Mat4) (L : Row4) (_hL : L ≠ 0)
    (_hW : ∀ x>0,IsPaperSymplectic (W x))
    (_hnormal : Tendsto (fun t => (d.rawFrame t)⁻¹*W t) atTop (𝓝 (1 : Mat4))),
    Tendsto (fun t => rowInvariant (dualRow L W t)) atTop (𝓝 (rowInvariant L))

theorem actualDualLimit_checked : ActualDualLimitSpec :=
  @Inflation.Modulation.dual_row_invariant_limit

def ConditionalOrderedLimitSpec : Prop :=
  ∀ (r m : ℝ) (_hr : r ≠ 0)
    (W : ℝ → Mat4) (_hW : NormalizedPhysicalFlow r m W)
    (_evidence : ConnectionData r W),
    (∀ ell>0,Tendsto (relativeResponse W ell) atTop (𝓝 (rowInvariant (observeRow (W ell))))) ∧
    Tendsto (fun ell => rowInvariant (observeRow (W ell))) (𝓝[>] (0 : ℝ))
      (𝓝 (sech (Real.pi*|r|/2)))

theorem conditionalOrderedLimit_checked : ConditionalOrderedLimitSpec :=
  @Inflation.Modulation.ordered_modulation_limit_of_connection

/-- The complete modulation statement as an independent proposition.
The type-equality checks below verify its quantifiers and order of limits. -/
def FullTheorem2SourceSpec : Prop :=
  ∀ (r m : ℝ),r ≠ 0 → 0 ≤ m →
    ∃ W : ℝ → Mat4,NormalizedPhysicalFlow r m W ∧
      (∀ ell>0,Tendsto (relativeResponse W ell) atTop (𝓝 (rowInvariant (observeRow (W ell))))) ∧
      Tendsto (fun ell => rowInvariant (observeRow (W ell))) (𝓝[>] (0 : ℝ))
        (𝓝 (sech (Real.pi*|r|/2)))

theorem source_target_type_matches : AsymptoticModulationLaw=FullTheorem2SourceSpec := rfl

theorem current_theorem2_target_type_matches : Inflation.Cosmology.theorem2Statement=FullTheorem2SourceSpec := rfl

theorem negative_coupling_connection (c : ℂ) (hc : c ≠ 0) :
    ‖connectionMinus c (-1)‖/‖connectionPlus c (-1)‖=Real.exp (-Real.pi/2) := by
  simpa using connection_ratio c (-1) hc (by norm_num)

theorem repeated_root_threshold : decayGap (3/2) 0=3/2 := by
  apply heavy_decayGap
  norm_num [physicalMassSq]

theorem massless_positive_gap (r : ℝ) (hr : r ≠ 0) : 0<decayGap r 0 :=
  (decayGap_bounds r 0 hr).1

theorem balanced_modulation_zero : rowInvariant (packRow 1 0 0 1)=0 := by
  norm_num [rowInvariant,envelopeAmplitude,amplitudeRadicand,rowTotal,rowSq,rowDot,
    systemRow,environmentRow,packRow]

theorem balanced_modulation_locally_lipschitz :
    ∃ K : ℝ≥0,∃ s ∈ 𝓝 (packRow 1 0 0 1),LipschitzOnWith K rowInvariant s := by
  apply rowInvariant_locally_lipschitz
  intro h
  have hq := congrFun h (0,0)
  norm_num [packRow] at hq

theorem zero_coupling_is_excluded : ¬ ((0 : ℝ) ≠ 0) := by simp

end InflationModulationTests

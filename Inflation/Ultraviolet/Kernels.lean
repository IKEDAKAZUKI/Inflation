import Inflation.Ultraviolet.BeamSplitter
import Inflation.Analysis.ImproperIntegralHalfLine
import Inflation.MukhanovSasaki.ChannelDictionary
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix

namespace Inflation

open Filter MeasureTheory Topology intervalIntegral
open scoped Topology Matrix.Norms.L2Operator

structure UVKernelData where
  r : ℝ → ℝ
  rInf : ℝ
  Kosc : ℝ → Mat4
  Krem : ℝ → Mat4
  Gtilde : ℝ → Mat4
  xStar : ℝ
  gK : ℝ → ℝ
  epsOsc : ℝ → ℝ
  epsRem : ℝ → ℝ
  epsTurn : ℝ → ℝ

def UVKernelData.epsUV (d : UVKernelData) (x : ℝ) : ℝ :=
  d.epsOsc x + d.epsRem x + d.epsTurn x
noncomputable def UVKernelData.theta (d : UVKernelData) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ u in d.xStar..x, d.r u / u

noncomputable def bsRotation4 (theta : ℝ) : Mat4 :=
  BS4.toMat4 (BS4.rotation theta)

noncomputable def rotateKernel (theta : ℝ) (K : Mat4) : Mat4 :=
  bsRotation4 (-theta) * K * bsRotation4 theta

/-- Full rotated oscillatory kernel, including its `1/x` factor. -/
noncomputable def UVKernelData.KoscRot (d : UVKernelData) (x : ℝ) : Mat4 :=
  rotateKernel (d.theta x) ((1 / x) • d.Kosc x)

/-- Rotated remainder after the beam-splitter dressing. -/
noncomputable def UVKernelData.KremRot (d : UVKernelData) (x : ℝ) : Mat4 :=
  rotateKernel (d.theta x) (d.Krem x)

/-- Conditional manuscript primitive
`P_rot(X)=lim_{R→∞} ∫_X^R K_osc^rot(u) du`. -/
noncomputable def UVKernelData.P (d : UVKernelData) (x : ℝ) : Mat4 :=
  improperIntegralAtTop d.KoscRot x

structure UVHypotheses (d : UVKernelData) (xMin cK : ℝ) : Prop where
  xMin_pos : 0 < xMin
  cK_nonneg : 0 ≤ cK
  rInf_ne_zero : d.rInf ≠ 0
  xStar_mem : xMin ≤ d.xStar
  turnLocallyIntegrable :
    LocallyIntervalIntegrableOnIci (fun u => d.r u / u) xMin
  oscillatoryLocallyIntegrable : LocallyIntervalIntegrableOnIci d.KoscRot xMin
  r_tends : Tendsto d.r atTop (𝓝 d.rInf)
  decomposition : ∀ x ≥ xMin,
    d.Gtilde x =
      (d.r x / (2 * x)) • BS4.kBS4 +
      (1 / x) • d.Kosc x + d.Krem x
  epsOsc_nonneg : ∀ x ≥ xMin, 0 ≤ d.epsOsc x
  epsRem_nonneg : ∀ x ≥ xMin, 0 ≤ d.epsRem x
  epsTurn_nonneg : ∀ x ≥ xMin, 0 ≤ d.epsTurn x
  epsOsc_tends : Tendsto d.epsOsc atTop (𝓝 0)
  epsRem_tends : Tendsto d.epsRem atTop (𝓝 0)
  epsTurn_tends : Tendsto d.epsTurn atTop (𝓝 0)
  epsOsc_antitone : AntitoneOn d.epsOsc (Set.Ici xMin)
  epsRem_antitone : AntitoneOn d.epsRem (Set.Ici xMin)
  epsTurn_antitone : AntitoneOn d.epsTurn (Set.Ici xMin)
  oscillatoryPrimitiveExists :
    ∀ x ≥ xMin, ImproperIntegrableAtTop d.KoscRot x
  oscillatoryPrimitiveBound : ∀ x ≥ xMin, ‖d.P x‖ ≤ d.epsOsc x
  remIntegrable : IntegrableOn d.Krem (Set.Ici xMin)
  remTailBound : ∀ x ≥ xMin,
    (∫ u in Set.Ici x, ‖d.Krem u‖) ≤ d.epsRem x
  turnIntegrable :
    IntegrableOn (fun u => |d.r u - d.rInf| / u) (Set.Ici xMin)
  turnTail : ∀ x ≥ xMin,
    (∫ u in Set.Ici x, |d.r u - d.rInf| / u) ≤ d.epsTurn x
  multiplierEnvelope : ∀ u ≥ xMin,
    ‖d.P u‖ * (‖d.KoscRot u‖ + ‖d.KremRot u‖) ≤ d.gK u
  multiplierNonneg : ∀ u ≥ xMin, 0 ≤ d.gK u
  multiplierIntegrable : IntegrableOn d.gK (Set.Ici xMin)
  multiplierTail : ∀ x ≥ xMin,
    (∫ u in Set.Ici x, d.gK u) ≤ cK * (d.epsOsc x + d.epsRem x)


/-- The turn tail uses a genuine Bochner-integrable nonnegative integrand;
its integral bound is never allowed to exploit `integral_undef`. -/
theorem UVHypotheses.turnTail_integrable
    {d : UVKernelData} {xMin cK x : ℝ}
    (h : UVHypotheses d xMin cK) (hx : xMin ≤ x) :
    IntegrableOn (fun u => |d.r u - d.rInf| / u) (Set.Ici x) := by
  exact h.turnIntegrable.mono_set (Set.Ici_subset_Ici.mpr hx)

/-- UV error envelopes are antitone, so a one-period shift toward larger
preparation scale cannot enlarge the certified tail error. -/
theorem UVHypotheses.epsUV_antitone
    {d : UVKernelData} {xMin cK : ℝ}
    (h : UVHypotheses d xMin cK) : AntitoneOn d.epsUV (Set.Ici xMin) := by
  intro a ha b hb hab
  exact add_le_add (add_le_add (h.epsOsc_antitone ha hb hab) (h.epsRem_antitone ha hb hab))
    (h.epsTurn_antitone ha hb hab)

noncomputable def logPreparationPeriod (rInf : ℝ) : ℝ :=
  2 * Real.pi / |rInf|
theorem oscillatoryPrimitive_hasImproperIntegral
    {d : UVKernelData} {xMin cK x : ℝ}
    (h : UVHypotheses d xMin cK) (hx : xMin ≤ x) :
    HasImproperIntegralAtTop d.KoscRot x (d.P x) := by
  exact hasImproperIntegralAtTop_improperIntegralAtTop
    (h.oscillatoryPrimitiveExists x hx)

theorem oscillatoryPrimitive_tendsto_zero
    {d : UVKernelData} {xMin cK : ℝ}
    (h : UVHypotheses d xMin cK) :
    Tendsto d.P atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun x => norm_nonneg (d.P x)) ?_ h.epsOsc_tends
  filter_upwards [eventually_ge_atTop xMin] with x hx
  exact h.oscillatoryPrimitiveBound x hx

theorem uvError_tends_zero
    {d : UVKernelData} {xMin cK : ℝ}
    (h : UVHypotheses d xMin cK) :
    Tendsto d.epsUV atTop (𝓝 0) := by
  change Tendsto (fun x => d.epsOsc x + d.epsRem x + d.epsTurn x)
    atTop (𝓝 0)
  simpa using (h.epsOsc_tends.add h.epsRem_tends).add h.epsTurn_tends

structure PersistentPropagatorData where
  S : ℝ → ℝ → Mat4
  sigmaIn : ℝ → Mat4
  sigmaE : Mat2
  epsIn : ℝ → ℝ
  limitCovariance : ℝ → Mat4

def PersistentPropagatorData.responseDet
    (sc : PersistentPropagatorData) (x x0 : ℝ) : ℝ :=
  Matrix.det (systemBlock (sc.S x x0))

def PersistentPropagatorData.noiseMatrix
    (sc : PersistentPropagatorData) (x x0 : ℝ) : Mat2 :=
  msChannelNoise (environmentBlock (sc.S x x0)) sc.sigmaE

def PersistentPropagatorData.noiseDet
    (sc : PersistentPropagatorData) (x x0 : ℝ) : ℝ :=
  Matrix.det (sc.noiseMatrix x x0)
def PersistentPropagatorData.covariance
    (sc : PersistentPropagatorData) (x x0 : ℝ) : Mat4 :=
  sc.S x x0 * sc.sigmaIn x0 * (sc.S x x0).transpose

/-- Quantitative manuscript-level conclusion.  Qualitative convergence and
log-periodicity are corollaries once `epsUV` and `epsIn` tend to zero. -/
structure UVStateChannelConclusion
    (d : UVKernelData) (sc : PersistentPropagatorData) (x : ℝ) : Prop where
  quantitativeBounds :
    ∃ C Cσ x0min : ℝ, 0 ≤ C ∧ 0 ≤ Cσ ∧
      ∀ x0 ≥ x0min,
        |sc.responseDet x
            (x0 * Real.exp (logPreparationPeriod d.rInf)) -
            sc.responseDet x x0| +
          |sc.noiseDet x
            (x0 * Real.exp (logPreparationPeriod d.rInf)) -
            sc.noiseDet x x0| ≤ C * d.epsUV x0 ∧
        ‖sc.covariance x x0 - sc.limitCovariance x‖ ≤
          Cσ * (d.epsUV x0 + sc.epsIn x0)


theorem UVStateChannelConclusion.response_periodic_tendsto
    {d : UVKernelData} {sc : PersistentPropagatorData} {x xMin cK : ℝ}
    (hUV : UVHypotheses d xMin cK)
    (h : UVStateChannelConclusion d sc x) :
    Tendsto (fun x0 =>
      sc.responseDet x (x0 * Real.exp (logPreparationPeriod d.rInf)) -
        sc.responseDet x x0) atTop (𝓝 0) := by
  rcases h.quantitativeBounds with ⟨C, Cσ, x0min, hC, hCσ, hb⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hR : Tendsto (fun x0 => C * d.epsUV x0) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (uvError_tends_zero hUV)
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hR
  filter_upwards [eventually_ge_atTop x0min] with x0 hx0
  have hb0 := (hb x0 hx0).1
  have hnonneg : 0 ≤
      |sc.noiseDet x (x0 * Real.exp (logPreparationPeriod d.rInf)) -
        sc.noiseDet x x0| := abs_nonneg _
  simpa [Real.norm_eq_abs] using
    (le_trans (le_add_of_nonneg_right hnonneg) hb0)

theorem UVStateChannelConclusion.covariance_tendsto
    {d : UVKernelData} {sc : PersistentPropagatorData} {x xMin cK : ℝ}
    (hUV : UVHypotheses d xMin cK)
    (hIn : Tendsto sc.epsIn atTop (𝓝 0))
    (h : UVStateChannelConclusion d sc x) :
    Tendsto (fun x0 => sc.covariance x x0) atTop
      (𝓝 (sc.limitCovariance x)) := by
  rcases h.quantitativeBounds with ⟨C, Cσ, x0min, hC, hCσ, hb⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsum : Tendsto (fun x0 => d.epsUV x0 + sc.epsIn x0)
      atTop (𝓝 0) := by
    simpa using (uvError_tends_zero hUV).add hIn
  have hR : Tendsto
      (fun x0 => Cσ * (d.epsUV x0 + sc.epsIn x0)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hsum
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hR
  filter_upwards [eventually_ge_atTop x0min] with x0 hx0
  exact (hb x0 hx0).2

/-- The dressing base point lies strictly in the positive physical domain. -/
theorem UVHypotheses.xStar_pos {d : UVKernelData} {xMin cK : ℝ}
    (h : UVHypotheses d xMin cK) : 0 < d.xStar :=
  lt_of_lt_of_le h.xMin_pos h.xStar_mem

/-- Safe conditional integral contract, including finite-interval existence. -/
theorem oscillatoryPrimitive_halfLine_contract
    {d : UVKernelData} {xMin cK x : ℝ}
    (h : UVHypotheses d xMin cK) (hx : xMin ≤ x) :
    HasHalfLineImproperIntegral d.KoscRot xMin x (d.P x) :=
  ⟨hx, h.oscillatoryLocallyIntegrable, oscillatoryPrimitive_hasImproperIntegral h hx⟩

theorem oscillatoryPrimitive_derivative_on_domain
    {d : UVKernelData} {xMin cK x : ℝ}
    (h : UVHypotheses d xMin cK)
    (hc : ContinuousOn d.KoscRot (Set.Ioi xMin)) (hx : xMin < x) :
    HasDerivAt d.P (-d.KoscRot x) x :=
  hasDerivAt_improperIntegralAtTop_on_Ici h.oscillatoryLocallyIntegrable hc
    h.oscillatoryPrimitiveExists hx

theorem dressingAngle_derivative_on_domain
    {d : UVKernelData} {xMin cK x : ℝ}
    (h : UVHypotheses d xMin cK)
    (hc : ContinuousOn (fun u => d.r u / u) (Set.Ioi xMin)) (hx : xMin < x) :
    HasDerivAt d.theta (d.r x / (2 * x)) x := by
  have hi := intervalIntegral.integral_hasDerivAt_right
    (h.turnLocallyIntegrable d.xStar h.xStar_mem x hx.le)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi x hx)
    (hc.continuousAt (isOpen_Ioi.mem_nhds hx))
  change HasDerivAt
    (fun y : ℝ => (1 / 2 : ℝ) * ∫ u in d.xStar..y, d.r u / u)
    (d.r x / (2 * x)) x
  have hx0 : x ≠ 0 := ne_of_gt (lt_trans h.xMin_pos hx)
  have he : (1 / 2 : ℝ) * (d.r x / x) = d.r x / (2 * x) := by
    field_simp [hx0]
  rw [← he]
  exact hi.const_mul (1 / 2 : ℝ)

end Inflation

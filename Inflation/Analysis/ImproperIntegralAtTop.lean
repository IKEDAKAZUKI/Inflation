import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Inflation

open Filter Topology intervalIntegral

/-- Conditional improper integral on `[X,∞)`.  Unlike `IntegrableOn (Set.Ici X)`,
this does not require absolute Bochner integrability. -/
def HasImproperIntegralAtTop
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (X : ℝ) (I : E) : Prop :=
  Tendsto (fun R : ℝ => ∫ u in X..R, f u) atTop (𝓝 I)

/-- Existence of a conditionally convergent improper integral. -/
def ImproperIntegrableAtTop
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (X : ℝ) : Prop :=
  ∃ I, HasImproperIntegralAtTop f X I

/-- The improper integral value is selected only after convergence has been
established.  It is never an independently selectable datum. -/
noncomputable def improperIntegralAtTop
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (X : ℝ) : E := by
  classical
  exact if h : ImproperIntegrableAtTop f X then Classical.choose h else 0
theorem hasImproperIntegralAtTop_improperIntegralAtTop
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {X : ℝ}
    (h : ImproperIntegrableAtTop f X) :
    HasImproperIntegralAtTop f X (improperIntegralAtTop f X) := by
  classical
  simp only [improperIntegralAtTop, dif_pos h]
  exact Classical.choose_spec h

theorem improperIntegralAtTop_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [T2Space E]
    {f : ℝ → E} {X : ℝ} {I : E}
    (h : HasImproperIntegralAtTop f X I) :
    improperIntegralAtTop f X = I := by
  have hex : ImproperIntegrableAtTop f X := ⟨I, h⟩
  exact tendsto_nhds_unique
    (hasImproperIntegralAtTop_improperIntegralAtTop hex) h

/-- A manuscript tail primitive is therefore uniquely determined by the
underlying oscillatory kernel whenever the improper limit exists. -/
theorem improperIntegralAtTop_unique
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [T2Space E]
    {f : ℝ → E} {X : ℝ} {I J : E}
    (hI : HasImproperIntegralAtTop f X I)
    (hJ : HasImproperIntegralAtTop f X J) : I = J :=
  tendsto_nhds_unique hI hJ


/-- Tail values at two lower endpoints differ by the finite interval integral.
This is the algebraic bridge needed to differentiate a conditional improper
primitive without assuming absolute integrability. -/
theorem improperIntegralAtTop_sub_eq_neg_intervalIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : Continuous f) {X Y : ℝ}
    (hX : ImproperIntegrableAtTop f X)
    (hY : ImproperIntegrableAtTop f Y) :
    improperIntegralAtTop f Y - improperIntegralAtTop f X =
      -(∫ u in X..Y, f u) := by
  have hx := hasImproperIntegralAtTop_improperIntegralAtTop hX
  have hy := hasImproperIntegralAtTop_improperIntegralAtTop hY
  have hsum : Tendsto
      (fun R : ℝ => (∫ u in X..Y, f u) + ∫ u in Y..R, f u)
      atTop (𝓝 ((∫ u in X..Y, f u) + improperIntegralAtTop f Y)) :=
    tendsto_const_nhds.add hy
  have hrewrite :
      (fun R : ℝ => ∫ u in X..R, f u) =
        (fun R : ℝ => (∫ u in X..Y, f u) + ∫ u in Y..R, f u) := by
    funext R
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := MeasureTheory.volume) X Y)
      (hf.intervalIntegrable (μ := MeasureTheory.volume) Y R)).symm
  change Tendsto (fun R : ℝ => ∫ u in X..R, f u) atTop
    (𝓝 (improperIntegralAtTop f X)) at hx
  rw [hrewrite] at hx
  have heq : improperIntegralAtTop f X =
      (∫ u in X..Y, f u) + improperIntegralAtTop f Y :=
    tendsto_nhds_unique hx hsum
  rw [heq]
  abel

/-- The derivative of a conditionally convergent tail primitive is the
negative integrand.  No `IntegrableOn (Ici X)` hypothesis is used. -/
theorem hasDerivAt_improperIntegralAtTop
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : Continuous f)
    (hAll : ∀ X : ℝ, ImproperIntegrableAtTop f X) (X : ℝ) :
    HasDerivAt (fun Y => improperIntegralAtTop f Y) (-f X) X := by
  have heq :
      (fun Y => improperIntegralAtTop f Y) =
        (fun Y => improperIntegralAtTop f X - ∫ u in X..Y, f u) := by
    funext Y
    have h := improperIntegralAtTop_sub_eq_neg_intervalIntegral
      hf (hAll X) (hAll Y)
    calc
      improperIntegralAtTop f Y =
          (improperIntegralAtTop f Y - improperIntegralAtTop f X) +
            improperIntegralAtTop f X := by abel
      _ = -(∫ u in X..Y, f u) + improperIntegralAtTop f X := by rw [h]
      _ = improperIntegralAtTop f X - ∫ u in X..Y, f u := by abel
  rw [heq]
  have hi := intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable (μ := MeasureTheory.volume) X X)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  change HasDerivAt
    ((fun _ : ℝ => improperIntegralAtTop f X) -
      (fun Y : ℝ => ∫ u in X..Y, f u)) (-f X) X
  simpa only [zero_sub] using
    (hasDerivAt_const X (improperIntegralAtTop f X)).sub hi


/-- Nonintegrability of the nonoscillatory ultraviolet kernel: the nonoscillatory
`1/u` tail does not define a conditionally convergent improper integral at
infinity.  This prevents a bare resonant `H/u` term from being disguised as an
"oscillatory" primitive by choosing an unrelated `P`. -/
theorem one_div_not_improperIntegrableAtTop :
    ¬ ImproperIntegrableAtTop (fun u : ℝ => 1 / u) 1 := by
  rintro ⟨I, hI⟩
  have htop : Tendsto (fun R : ℝ => ∫ u in (1 : ℝ)..R, 1 / u) atTop atTop := by
    have hlog : Tendsto (fun R : ℝ => Real.log R) atTop atTop := Real.tendsto_log_atTop
    apply hlog.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [integral_one_div_of_pos (by norm_num) hR]
    simp
  exact not_tendsto_nhds_of_tendsto_atTop htop I hI

end Inflation

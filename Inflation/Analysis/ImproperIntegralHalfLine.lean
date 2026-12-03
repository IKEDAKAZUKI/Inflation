import Inflation.Analysis.ImproperIntegralAtTop

namespace Inflation
open Filter Topology MeasureTheory intervalIntegral Set

/-- The finite intervals in a conditional tail must be genuinely integrable.
No absolute integrability on the infinite half-line is required. -/
def LocallyIntervalIntegrableOnIci
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (a : ℝ) : Prop :=
  ∀ u ≥ a, ∀ v ≥ a, IntervalIntegrable f volume u v

/-- Local interval integrability and conditional convergence on a half-line.
The convergence component is expressed by `HasImproperIntegralAtTop`. -/
structure HasHalfLineImproperIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (a X : ℝ) (I : E) : Prop where
  lower_mem : a ≤ X
  locally_integrable : LocallyIntervalIntegrableOnIci f a
  converges : HasImproperIntegralAtTop f X I

/-- Exact finite-interval difference of tails on the allowed half-line. -/
theorem improperIntegralAtTop_sub_on_Ici
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {a X Y : ℝ}
    (hf : LocallyIntervalIntegrableOnIci f a)
    (hX : a ≤ X) (hY : a ≤ Y)
    (iX : ImproperIntegrableAtTop f X) (iY : ImproperIntegrableAtTop f Y) :
    improperIntegralAtTop f Y - improperIntegralAtTop f X =
      -(∫ u in X..Y, f u) := by
  have hx := hasImproperIntegralAtTop_improperIntegralAtTop iX
  have hy := hasImproperIntegralAtTop_improperIntegralAtTop iY
  have hs : Tendsto
      (fun R : ℝ => (∫ u in X..Y, f u) + ∫ u in Y..R, f u)
      atTop (𝓝 ((∫ u in X..Y, f u) + improperIntegralAtTop f Y)) :=
    tendsto_const_nhds.add hy
  have he : (fun R : ℝ => (∫ u in X..Y, f u) + ∫ u in Y..R, f u)
      =ᶠ[atTop] (fun R : ℝ => ∫ u in X..R, f u) := by
    filter_upwards [eventually_ge_atTop a] with R hR
    exact intervalIntegral.integral_add_adjacent_intervals (hf X hX Y hY) (hf Y hY R hR)
  have hvalue : improperIntegralAtTop f X =
      (∫ u in X..Y, f u) + improperIntegralAtTop f Y :=
    tendsto_nhds_unique hx (hs.congr' he)
  rw [hvalue]
  abel

/-- Local differentiation is valid inside the physical half-line. No value
or regularity of the kernel below a is assumed. -/
theorem hasDerivAt_improperIntegralAtTop_on_Ici
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {a X : ℝ}
    (hf : LocallyIntervalIntegrableOnIci f a)
    (hc : ContinuousOn f (Ioi a))
    (hAll : ∀ Y ≥ a, ImproperIntegrableAtTop f Y) (hX : a < X) :
    HasDerivAt (fun Y => improperIntegralAtTop f Y) (-f X) X := by
  have hcont : ContinuousAt f X := hc.continuousAt (isOpen_Ioi.mem_nhds hX)
  have hmeas : StronglyMeasurableAtFilter f (𝓝 X) :=
    hc.stronglyMeasurableAtFilter isOpen_Ioi X hX
  have hi := intervalIntegral.integral_hasDerivAt_right
    (hf X hX.le X hX.le) hmeas hcont
  have hd : HasDerivAt
      (fun Y => improperIntegralAtTop f X - ∫ u in X..Y, f u) (-f X) X := by
    change HasDerivAt
      ((fun _ : ℝ => improperIntegralAtTop f X) -
        (fun Y : ℝ => ∫ u in X..Y, f u)) (-f X) X
    simpa only [zero_sub] using
      (hasDerivAt_const X (improperIntegralAtTop f X)).sub hi
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hX] with Y hY
  have hv := improperIntegralAtTop_sub_on_Ici hf hX.le hY.le
    (hAll X hX.le) (hAll Y hY.le)
  calc
    improperIntegralAtTop f Y =
        (improperIntegralAtTop f Y - improperIntegralAtTop f X) +
          improperIntegralAtTop f X := by abel
    _ = improperIntegralAtTop f X - ∫ u in X..Y, f u := by rw [hv]; abel

end Inflation

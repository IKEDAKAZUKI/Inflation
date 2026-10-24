import Inflation

/-! Independent complete specifications applied directly to the public theorem.
No analytic connection witness is supplied to either final statement. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace InflationTheorem2CompletionTests
open Inflation Inflation.Features Inflation.Modulation MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator

def PhysicalTheorem2Spec : Prop :=
  ∀ (r m : ℝ),r ≠ 0 → 0 ≤ m →
    ∃ W : ℝ → Mat4,NormalizedPhysicalFlow r m W ∧
      (∀ ell>0,Tendsto (relativeResponse W ell) atTop (𝓝 (rowInvariant (observeRow (W ell))))) ∧
      Tendsto (fun ell => rowInvariant (observeRow (W ell))) (𝓝[>] (0:ℝ))
        (𝓝 (sech (Real.pi*|r|/2)))

theorem physical_theorem2_checked : PhysicalTheorem2Spec := Inflation.Cosmology.theorem2

def EvidenceConstructionSpec : Prop :=
  ∀ (r m : ℝ) (hr : r ≠ 0) (W : ℝ → Mat4) (hW : NormalizedPhysicalFlow r m W),
    Nonempty (AnalyticConnectionEvidence r W)

theorem evidence_construction_checked : EvidenceConstructionSpec :=
  @Inflation.Modulation.analytic_connection_evidence_exists

def E29Spec : Prop :=
  ∀ (r m gamma : ℝ) (hr : r ≠ 0) (hg0 : 0<gamma) (hg : gamma<decayGap r m)
    (W : ℝ → Mat4) (hW : NormalizedPhysicalFlow r m W),
    ∃ C1 C2 ell0 t0 : ℝ,0≤C1 ∧ 0≤C2 ∧ 0<ell0 ∧ 0<t0 ∧
      ∀ ell t : ℝ,0<ell → ell≤ell0 → t0≤t →
        |relativeResponse W ell t-sech (Real.pi*|r|/2)|≤C1/t+C2*ell^gamma

theorem e29_checked : E29Spec := @Inflation.Cosmology.theorem2_finite_scale

def NormalizationNonzeroSpec : Prop :=
  ∀ (r m : ℝ),r ≠ 0 → actualNormalization r m ≠ 0

theorem normalization_nonzero_checked : NormalizationNonzeroSpec :=
  @Inflation.Modulation.actualNormalization_ne_zero

def PhysicalUVGramSpec : Prop :=
  ∀ (r m : ℝ),r ≠ 0 →
    Tendsto (fun x => rowMass (actualAdjoint r m x)) atTop
      (𝓝 (8*(‖connectionPlus (legendreEndpointCoefficient r (m^2+r^2)) r‖^2+
        ‖connectionMinus (legendreEndpointCoefficient r (m^2+r^2)) r‖^2))) ∧
    Tendsto (fun x => rowDet (actualAdjoint r m x)) atTop
      (𝓝 (4*(‖connectionPlus (legendreEndpointCoefficient r (m^2+r^2)) r‖^2-
        ‖connectionMinus (legendreEndpointCoefficient r (m^2+r^2)) r‖^2)))

theorem physical_uv_gram_checked : PhysicalUVGramSpec := @Inflation.Modulation.actualAdjoint_gram_limits

theorem negative_massless_case :
    ∃ W : ℝ → Mat4,NormalizedPhysicalFlow (-1) 0 W ∧
      (∀ ell>0,Tendsto (relativeResponse W ell) atTop (𝓝 (rowInvariant (observeRow (W ell))))) ∧
      Tendsto (fun ell => rowInvariant (observeRow (W ell))) (𝓝[>] (0:ℝ))
        (𝓝 (sech (Real.pi/2))) := by
  simpa using Inflation.Cosmology.theorem2 (-1) 0 (by norm_num) (by norm_num)

theorem repeated_root_all_rates (gamma : ℝ) (hg0 : 0<gamma) (hg : gamma<3/2)
    (W : ℝ → Mat4) (hW : NormalizedPhysicalFlow (3/2) 0 W) :
    ∃ C1 C2 ell0 t0 : ℝ,0≤C1 ∧ 0≤C2 ∧ 0<ell0 ∧ 0<t0 ∧
      ∀ ell t : ℝ,0<ell → ell≤ell0 → t0≤t →
        |relativeResponse W ell t-sech (Real.pi*|3/2|/2)|≤C1/t+C2*ell^gamma := by
  apply Inflation.Cosmology.theorem2_finite_scale (3/2) 0 gamma (by norm_num) hg0 _ W hW
  have he : decayGap (3/2) 0=3/2 := heavy_decayGap _ _ (by norm_num [physicalMassSq])
  rw [he]
  exact hg

end InflationTheorem2CompletionTests

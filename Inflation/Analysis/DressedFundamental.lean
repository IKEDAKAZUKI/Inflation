import Inflation.Analysis.VolterraConstruction
import Inflation.Symplectic.NormalizedFlow
import Inflation.Analysis.CovariancePerturbation

namespace Inflation
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable def dressedFundamental (a : ℝ) (P Ko Kr : ℝ → Mat4)
    (hL : IntegrableOn (fun u => nearIdentityGenerator (P u) (Ko u) (Kr u)) (Ioi a))
    (x : ℝ) : Mat4 :=
  (1 - P x) * normalizedHalfLineSolution a
    (fun u => nearIdentityGenerator (P u) (Ko u) (Kr u)) hL x

theorem dressedFundamental_tendsto (a : ℝ) (P Ko Kr : ℝ → Mat4)
    (hL : IntegrableOn (fun u => nearIdentityGenerator (P u) (Ko u) (Kr u)) (Ioi a))
    (hP : Tendsto P atTop (𝓝 (0 : Mat4))) :
    Tendsto (dressedFundamental a P Ko Kr hL) atTop (𝓝 (1 : Mat4)) := by
  have hc : Tendsto (fun _ : ℝ => (1 : Mat4)) atTop (𝓝 (1 : Mat4)) := tendsto_const_nhds
  convert! (hc.sub hP).mul (normalizedHalfLine_tendsto hL) using 1 <;> simp [dressedFundamental]

theorem dressedFundamental_hasDerivAt (a : ℝ) (P Ko Kr : ℝ → Mat4)
    (hL : IntegrableOn (fun u => nearIdentityGenerator (P u) (Ko u) (Kr u)) (Ioi a))
    (hc : ContinuousOn (fun u => nearIdentityGenerator (P u) (Ko u) (Kr u)) (Ioi a))
    {x : ℝ} (hx : a < x) (hP : ‖P x‖ ≤ (1 / 2 : ℝ))
    (hdP : HasDerivAt P (-Ko x) x) :
    HasDerivAt (dressedFundamental a P Ko Kr hL)
      ((Ko x + Kr x) * dressedFundamental a P Ko Kr hL x) x := by
  let Z := normalizedHalfLineSolution a
    (fun u => nearIdentityGenerator (P u) (Ko u) (Kr u)) hL
  have hq : HasDerivAt (fun y => (1 : Mat4) - P y) (Ko x) x := by
    convert! (hasDerivAt_const x (1 : Mat4)).sub hdP using 1 <;> simp
  have hz := normalizedHalfLine_hasDerivAt hL hc hx
  have hf := hq.mul hz
  have halg : Ko x * Z x + (1 - P x) *
      (nearIdentityGenerator (P x) (Ko x) (Kr x) * Z x) =
      (Ko x + Kr x) * ((1 - P x) * Z x) := by
    rw [← mul_assoc (1 - P x), nearIdentity_generator_factorization hP]
    noncomm_ring
  change HasDerivAt (dressedFundamental a P Ko Kr hL)
    (Ko x * Z x + (1 - P x) *
      (nearIdentityGenerator (P x) (Ko x) (Kr x) * Z x)) x at hf
  rw [halg] at hf
  exact hf

/-- Symplecticity is deduced from the equation and normalization of the
constructed solution, not supplied as data about that solution. -/
theorem dressedFundamental_symplectic (a : ℝ) (P Ko Kr : ℝ → Mat4)
    (hL : IntegrableOn (fun u => nearIdentityGenerator (P u) (Ko u) (Kr u)) (Ioi a))
    (hc : ContinuousOn (fun u => nearIdentityGenerator (P u) (Ko u) (Kr u)) (Ioi a))
    (hP : ∀ x ∈ Ioi a, ‖P x‖ ≤ (1 / 2 : ℝ))
    (hdP : ∀ x ∈ Ioi a, HasDerivAt P (-Ko x) x)
    (htP : Tendsto P atTop (𝓝 (0 : Mat4)))
    (hK : ∀ x ∈ Ioi a,
      (Ko x + Kr x).transpose * omega4 + omega4 * (Ko x + Kr x) = 0) :
    ∀ x ∈ Ioi a, IsPaperSymplectic (dressedFundamental a P Ko Kr hL x) := by
  apply normalized_fundamental_symplectic
    (K := fun x => Ko x + Kr x)
  · intro x hx
    exact dressedFundamental_hasDerivAt a P Ko Kr hL hc hx (hP x hx) (hdP x hx)
  · exact hK
  · exact dressedFundamental_tendsto a P Ko Kr hL htP

end Inflation

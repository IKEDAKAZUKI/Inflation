import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-! Absolute integral-norm summability supplies the Bochner domain before
series and integral are interchanged. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory Filter Topology
open scoped ENNReal

theorem bochner_series_integrable {α E ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Countable ι]
    (mu : Measure α) (F : ι → α → E) (f : α → E)
    (hF : ∀ i, Integrable (F i) mu)
    (hN : Summable (fun i => ∫ a, ‖F i a‖ ∂mu))
    (hS : ∀ᵐ a ∂mu, HasSum (fun i => F i a) (f a)) : Integrable f mu := by
  let L : ι → Lp E 1 mu := fun i => (memLp_one_iff_integrable.mpr (hF i)).toLp (F i)
  have hLn (i : ι) : ‖L i‖ = ∫ a, ‖F i a‖ ∂mu := by
    rw [L1.norm_eq_integral_norm]
    exact integral_congr_ae ((memLp_one_iff_integrable.mpr (hF i)).coeFn_toLp.fun_comp norm)
  have hn : Summable (fun i => ‖L i‖) := by simpa only [hLn] using hN
  have hne : (∑' i, ‖L i‖ₑ) ≠ ∞ := by
    have hnn : Summable (fun i => ‖L i‖₊) := NNReal.summable_coe.mp hn
    change (∑' i, (‖L i‖₊ : ℝ≥0∞)) ≠ ∞
    exact ENNReal.tsum_coe_ne_top_iff_summable.mpr hnn
  have hlim := Lp.hasSum_coeFn_tsum hne
  have hae : ∀ᵐ a ∂mu, ∀ i : ι, L i a = F i a :=
    ae_all_iff.mpr (fun i => (memLp_one_iff_integrable.mpr (hF i)).coeFn_toLp)
  have he : (fun a => (∑' i, L i) a) =ᵐ[mu] f := by
    filter_upwards [hlim,hae,hS] with a hl ha hs
    have h : HasSum (fun i => F i a) ((∑' i, L i) a) := by simpa only [ha] using hl
    exact h.unique hs
  exact (memLp_one_iff_integrable.mp (Lp.memLp (∑' i, L i))).congr he

theorem bochner_series_integral {α E ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Countable ι]
    (mu : Measure α) (F : ι → α → E) (f : α → E)
    (hF : ∀ i, Integrable (F i) mu)
    (hN : Summable (fun i => ∫ a, ‖F i a‖ ∂mu))
    (hS : ∀ᵐ a ∂mu, HasSum (fun i => F i a) (f a)) :
    HasSum (fun i => ∫ a, F i a ∂mu) (∫ a, f a ∂mu) := by
  have h := hasSum_integral_of_summable_integral_norm hF hN
  have he : (∫ a, (∑' i, F i a) ∂mu) = ∫ a, f a ∂mu :=
    integral_congr_ae (hS.mono (fun a h => h.tsum_eq))
  exact he ▸ h

end Inflation.Bosonic

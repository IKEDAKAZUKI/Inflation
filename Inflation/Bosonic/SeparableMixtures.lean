import Inflation.Bosonic.PlaneFrameChannel
import Mathlib.Analysis.Convex.Integral

section


/-! Normalized continuous mixtures belong to the original closed convex set.
Zero-weight outcomes are removed by the probability measure itself. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace Filter Topology FockTraceClass
open scoped ENNReal NNReal ComplexOrder

theorem closed_convex_normalized_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (C : Set E) (hc : Convex ℝ C) (hclosed : IsClosed C)
    (f : ℝ × ℝ → E) (hf : Continuous f) (hI : Integrable f)
    (hweight : (∫ p : ℝ × ℝ, ‖f p‖)=1)
    (hC : ∀ p, f p ≠ 0 → ‖f p‖⁻¹ • f p ∈ C) :
    (∫ p : ℝ × ℝ, f p) ∈ C := by
  let w : ℝ × ℝ → ℝ≥0 := fun p => ‖f p‖₊
  have hw : Measurable w := hf.nnnorm.measurable
  let nu : Measure (ℝ × ℝ) := volume.withDensity (fun p => (w p : ℝ≥0∞))
  have hmass : nu Set.univ=1 := by
    change (volume.withDensity (fun p => (w p : ℝ≥0∞))) Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    have h := ofReal_integral_eq_lintegral_ofReal hI.norm
      (Eventually.of_forall (fun p => norm_nonneg (f p)))
    rw [hweight,ENNReal.ofReal_one] at h
    simpa only [w,← ENNReal.ofReal_coe_nnreal,coe_nnnorm] using h.symm
  letI : IsProbabilityMeasure nu := ⟨hmass⟩
  let g : ℝ × ℝ → E := fun p => ‖f p‖⁻¹ • f p
  have hfg : (fun p => w p • g p)=f := by
    funext p
    change ‖f p‖ • (‖f p‖⁻¹ • f p)=f p
    by_cases hp : f p=0
    · simp [hp]
    · rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp),one_smul]
  have hg : Integrable g nu := by
    apply (integrable_withDensity_iff_integrable_smul hw).mpr
    simpa only [hfg] using hI
  have hmem : ∀ᵐ p ∂nu, g p ∈ C := by
    apply (ae_withDensity_iff hw.coe_nnreal_ennreal).mpr
    filter_upwards [] with p hp
    apply hC p
    intro hz
    apply hp
    simp [w,hz]
  have hi := hc.integral_mem hclosed hmem hg
  have he := integral_withDensity_eq_integral_smul (μ := (volume : Measure (ℝ × ℝ))) hw g
  change (∫ p, g p ∂nu)=(∫ p : ℝ × ℝ, w p • g p) at he
  rw [hfg] at he
  exact he ▸ hi

theorem normalized_product_dyad_separable {ι κ : Type*}
    (u : FockSpace ι) (v : FockSpace κ) (hu : ‖u‖=1) (hv : v ≠ 0) :
    IsSeparable (‖rankOneOp (fockProduct u v) (fockProduct u v)‖⁻¹ •
      rankOneOp (fockProduct u v) (fockProduct u v)) := by
  have hp : fockProduct u v ≠ 0 := by
    intro h
    have hn := congrArg norm h
    exact hv (by simpa only [fock_product_norm,hu,one_mul,norm_zero,norm_eq_zero] using hn)
  have hnorm : normalizedFock (fockProduct u v)=fockProduct u (normalizedFock v) := by
    simp only [normalizedFock,fock_product_norm,hu,one_mul,fock_product_smul_right]
  have he : ‖rankOneOp (fockProduct u v) (fockProduct u v)‖⁻¹ •
      rankOneOp (fockProduct u v) (fockProduct u v) =
      rankOneOp (normalizedFock (fockProduct u v)) (normalizedFock (fockProduct u v)) := by
    let x := fockProduct u v
    change ‖rankOneOp x x‖⁻¹ • rankOneOp x x=rankOneOp (normalizedFock x) (normalizedFock x)
    rw [rankOneOp_norm,← pow_two]
    nth_rw 1 [← normalized_rank_one_weight x]
    rw [smul_smul,inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)),one_smul]
  rw [he,hnorm]
  exact product_pure_isSeparable u (normalizedFock v) hu (normalized_fock_norm v hv)

end Inflation.Bosonic

end

end

section


/-! Normalized trace-norm mixtures of measurable outcome densities.
Only almost-everywhere membership is needed, including zero-weight outcomes. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace Filter Topology FockTraceClass
open scoped ENNReal NNReal ComplexOrder

theorem strongly_measurable_normalized_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (C : Set E) (hc : Convex ℝ C) (hclosed : IsClosed C)
    (f : ℝ → E) (hf : StronglyMeasurable f) (hI : Integrable f)
    (hweight : (∫ p : ℝ, ‖f p‖)=1)
    (hC : ∀ᵐ p ∂(volume : Measure ℝ), f p ≠ 0 → ‖f p‖⁻¹ • f p ∈ C) :
    (∫ p : ℝ, f p) ∈ C := by
  let w : ℝ → ℝ≥0 := fun p => ‖f p‖₊
  have hw : Measurable w := hf.nnnorm.measurable
  let nu : Measure (ℝ) := volume.withDensity (fun p => (w p : ℝ≥0∞))
  have hmass : nu Set.univ=1 := by
    change (volume.withDensity (fun p => (w p : ℝ≥0∞))) Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    have h := ofReal_integral_eq_lintegral_ofReal hI.norm
      (Eventually.of_forall (fun p => norm_nonneg (f p)))
    rw [hweight,ENNReal.ofReal_one] at h
    simpa only [w,← ENNReal.ofReal_coe_nnreal,coe_nnnorm] using h.symm
  letI : IsProbabilityMeasure nu := ⟨hmass⟩
  let g : ℝ → E := fun p => ‖f p‖⁻¹ • f p
  have hfg : (fun p => w p • g p)=f := by
    funext p
    change ‖f p‖ • (‖f p‖⁻¹ • f p)=f p
    by_cases hp : f p=0
    · simp [hp]
    · rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp),one_smul]
  have hg : Integrable g nu := by
    apply (integrable_withDensity_iff_integrable_smul hw).mpr
    simpa only [hfg] using hI
  have hmem : ∀ᵐ p ∂nu, g p ∈ C := by
    apply (ae_withDensity_iff hw.coe_nnreal_ennreal).mpr
    filter_upwards [hC] with p hpC hp
    apply hpC
    intro hz
    apply hp
    simp [w,hz]
  have hi := hc.integral_mem hclosed hmem hg
  have he := integral_withDensity_eq_integral_smul (μ := (volume : Measure (ℝ))) hw g
  change (∫ p, g p ∂nu)=(∫ p : ℝ, w p • g p) at he
  rw [hfg] at he
  exact he ▸ hi

theorem measurable_normalized_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (C : Set E) (hc : Convex ℝ C) (hclosed : IsClosed C)
    (f : ℝ → E) (hI : Integrable f) (hweight : (∫ q : ℝ, ‖f q‖)=1)
    (hC : ∀ᵐ q ∂(volume : Measure ℝ), f q ≠ 0 → ‖f q‖⁻¹ • f q ∈ C) :
    (∫ q : ℝ, f q) ∈ C := by
  let g := hI.aestronglyMeasurable.mk f
  have he : f =ᵐ[volume] g := hI.aestronglyMeasurable.ae_eq_mk
  have hg : StronglyMeasurable g := hI.aestronglyMeasurable.stronglyMeasurable_mk
  have hw : (∫ q : ℝ, ‖g q‖)=1 := (integral_congr_ae (he.fun_comp norm)).symm.trans hweight
  have hmem : ∀ᵐ q ∂(volume : Measure ℝ), g q ≠ 0 → ‖g q‖⁻¹ • g q ∈ C := by
    filter_upwards [he,hC] with q hq hcq
    simpa only [← hq] using hcq
  rw [integral_congr_ae he]
  exact strongly_measurable_normalized_integral C hc hclosed g hg (hI.congr he) hw hmem

end Inflation.Bosonic

end

end

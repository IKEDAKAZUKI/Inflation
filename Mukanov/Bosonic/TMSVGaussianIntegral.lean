import Mukanov.Bosonic.TMSVCoherentKernel
import Mukanov.Bosonic.WeylGaussianIntegral

/-! A convergent Hilbert-valued Gaussian representation of the original TMSV.
This is an equality with the existing Schmidt series. The integral is in the
original Hilbert space and has an explicit integrable Gaussian norm. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open Filter Topology InnerProductSpace MeasureTheory

lemma complex_star_mul_norm_sq (z : ℂ) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq]
  exact Complex.normSq_eq_conj_mul_self.symm

lemma plane_gaussian_radial_norm (b : ℝ) (p : ℝ × ℝ) :
    ‖planeGaussian b 0 0 0 p‖ = Real.exp (-b * ‖planeAmplitude p‖ ^ 2) := by
  simp only [planeGaussian, zero_mul, add_zero]
  rw [mul_assoc, complex_star_mul_norm_sq]
  rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.norm_exp, Complex.ofReal_re]

/-- The real width is positive throughout the full normalized TMSV range. -/
lemma tmsv_gaussian_width_pos (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) :
    0 < 1 - lam ^ 2 := by
  nlinarith

/-- The same coefficient-plane amplitude is used by the established Weyl integral. -/
def tmsvCoherentIntegrand (lam : ℝ) (p : ℝ × ℝ) : FockSpace (ℕ × ℕ) :=
  planeGaussian 1 0 0 0 p •
    jointExponential (planeAmplitude p, (lam : ℂ) * star (planeAmplitude p))

/-- An exact norm identity supplies the L1 majorant before any integration. -/
lemma tmsv_coherent_integrand_norm (lam : ℝ) (p : ℝ × ℝ) :
    ‖tmsvCoherentIntegrand lam p‖ =
      ‖planeGaussian ((1 - lam ^ 2) / 2) 0 0 0 p‖ := by
  rw [tmsvCoherentIntegrand, norm_smul, plane_gaussian_radial_norm,
    joint_exponential_norm, plane_gaussian_radial_norm]
  simp only [Prod.fst, Prod.snd, norm_mul, norm_star, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]
  rw [← Real.exp_add]
  congr 1
  ring

lemma tmsv_coherent_integrand_continuous (lam : ℝ) :
    Continuous (tmsvCoherentIntegrand lam) := by
  exact (plane_gaussian_continuous 1 0 0 0).smul
    (joint_exponential_continuous.comp (plane_amplitude_continuous.prodMk
      (plane_amplitude_continuous.star.const_mul (lam : ℂ))))

/-- The full infinite-support vector integral is absolutely integrable. -/
theorem tmsv_coherent_integrand_integrable (lam : ℝ)
    (h0 : 0 ≤ lam) (h1 : lam < 1) : Integrable (tmsvCoherentIntegrand lam) := by
  have hb : 0 < (1 - lam ^ 2) / 2 := half_pos (tmsv_gaussian_width_pos lam h0 h1)
  apply (plane_gaussian_integrable _ hb 0 0 0).norm.mono'
    (tmsv_coherent_integrand_continuous lam).aestronglyMeasurable
  filter_upwards [] with p
  exact le_of_eq (tmsv_coherent_integrand_norm lam p)

lemma joint_exponential_inner_tmsv_integrand (lam : ℝ) (u v : ℂ) (p : ℝ × ℝ) :
    inner ℂ (jointExponential (u, v)) (tmsvCoherentIntegrand lam p) =
      planeGaussian 1 (star u) ((lam : ℂ) * star v) 0 p := by
  simp only [tmsvCoherentIntegrand, inner_smul_right, joint_exponential_inner,
    planeGaussian, Prod.fst, Prod.snd, zero_mul, add_zero, ← Complex.exp_add]
  congr 1
  ring

lemma joint_exponential_inner_tmsv_integral (lam : ℝ)
    (h0 : 0 ≤ lam) (h1 : lam < 1) (u v : ℂ) :
    inner ℂ (jointExponential (u, v)) (∫ p : ℝ × ℝ, tmsvCoherentIntegrand lam p) =
      (Real.pi : ℂ) * Complex.exp ((lam : ℂ) * star u * star v) := by
  change (innerSL ℂ (jointExponential (u, v))) (∫ p, tmsvCoherentIntegrand lam p) = _
  rw [← (innerSL ℂ (jointExponential (u, v))).integral_comp_comm
    (tmsv_coherent_integrand_integrable lam h0 h1)]
  simp only [innerSL_apply_apply, joint_exponential_inner_tmsv_integrand]
  rw [plane_gaussian_integral 1 (by norm_num)]
  norm_num
  congr 1
  ring

/-- Equality can be tested against the already proved total coherent products. -/
lemma eq_of_joint_exponential_inner (x y : FockSpace (ℕ × ℕ))
    (h : ∀ p : ℂ × ℂ, inner ℂ (jointExponential p) x =
      inner ℂ (jointExponential p) y) : x = y := by
  have hz : x - y ∈ (Submodule.span ℂ (Set.range jointExponential))ᗮ := by
    apply (Submodule.mem_orthogonal _ _).mpr
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨p, rfl⟩ := hv
      simp only [inner_sub_right, h p, sub_self]
    | zero => simp
    | add u v hu hv ihu ihv => simp only [inner_add_left, ihu, ihv, add_zero]
    | smul c u hu ihu => simp only [inner_smul_left, ihu, mul_zero]
  have ho : (Submodule.span ℂ (Set.range jointExponential))ᗮ = ⊥ := by
    rw [← Submodule.orthogonal_closure, joint_exponential_total,
      Submodule.top_orthogonal_eq_bot]
  rw [ho, Submodule.mem_bot] at hz
  exact sub_eq_zero.mp hz

/-- The integral reconstructs the ORIGINAL normalized Schmidt vector. -/
theorem tmsv_coherent_integral (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) :
    (Real.sqrt (1 - lam ^ 2) / Real.pi : ℂ) •
        (∫ p : ℝ × ℝ, tmsvCoherentIntegrand lam p) =
      schmidtVector (tmsvCoefficient lam) := by
  apply eq_of_joint_exponential_inner
  rintro ⟨u, v⟩
  rw [inner_smul_right, joint_exponential_inner_tmsv_integral lam h0 h1,
    joint_exponential_inner_tmsv lam h0 h1]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

end Mukanov.Bosonic

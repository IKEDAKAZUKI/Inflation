import Inflation.Bosonic.ExponentialProducts
import Inflation.Bosonic.TensorObservables
import Inflation.Bosonic.WeylGaussianIntegral

section


/-! Coherent kernels of the original infinite-support TMSV vector.
The coefficient series, norm, and inner products refer to the existing Fock
representation and the existing `tmsvCoefficient`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace MeasureTheory

/-- A convenient name for the original product of exponential vectors. -/
def jointExponential (p : ℂ × ℂ) : FockSpace (ℕ × ℕ) :=
  fockProduct (exponentialVector p.1) (exponentialVector p.2)

lemma joint_exponential_inner (p q : ℂ × ℂ) :
    inner ℂ (jointExponential p) (jointExponential q) =
      Complex.exp (star p.1 * q.1 + star p.2 * q.2) := by
  rw [jointExponential, jointExponential, fock_product_inner,
    exponential_vector_inner, exponential_vector_inner, ← Complex.exp_add]

lemma joint_exponential_norm_sq (p : ℂ × ℂ) :
    ‖jointExponential p‖ ^ 2 = Real.exp (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
  rw [jointExponential, fock_product_norm, mul_pow,
    exponential_vector_norm_sq, exponential_vector_norm_sq, ← Real.exp_add]

lemma joint_exponential_norm (p : ℂ × ℂ) :
    ‖jointExponential p‖ = Real.exp ((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2) := by
  have he : Real.exp ((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2) ^ 2 =
      Real.exp (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  nlinarith [joint_exponential_norm_sq p, norm_nonneg (jointExponential p),
    Real.exp_pos ((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2)]

lemma joint_exponential_continuous : Continuous jointExponential := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hs : Continuous (fun q : ℂ × ℂ => ‖jointExponential q - jointExponential p‖ ^ 2) := by
    simp_rw [@norm_sub_sq ℂ, joint_exponential_norm_sq, joint_exponential_inner]
    fun_prop
  have h := (Real.continuous_sqrt.comp hs).continuousAt (x := p)
  simp only [ContinuousAt, Function.comp_def, Real.sqrt_sq (norm_nonneg _),
    sub_self, norm_zero] at h
  norm_num at h
  exact h

lemma joint_exponential_total :
    (Submodule.span ℂ (Set.range jointExponential)).topologicalClosure = ⊤ :=
  exponential_product_total

lemma exponential_coefficient_mul (u v : ℂ) (m : ℕ) :
    exponentialCoefficient u m * exponentialCoefficient v m =
      (u * v) ^ m / (m.factorial : ℂ) := by
  have hs : (Real.sqrt (m.factorial : ℝ) : ℂ) ^ 2 = (m.factorial : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg m.factorial : (0 : ℝ) ≤ m.factorial)
  simp only [exponentialCoefficient, div_mul_div_comm, ← mul_pow, ← sq, hs]

/-- The actual TMSV coefficient series has its closed coherent kernel. -/
theorem joint_exponential_inner_tmsv (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1)
    (u v : ℂ) :
    inner ℂ (jointExponential (u, v)) (schmidtVector (tmsvCoefficient lam)) =
      (Real.sqrt (1 - lam ^ 2) : ℂ) * Complex.exp ((lam : ℂ) * star u * star v) := by
  have hs := schmidt_series_summable (tmsvCoefficient lam)
    (tmsv_coefficient_sum h0 h1).summable (tmsv_coefficient_nonneg h0)
  have hi := (innerSL ℂ (jointExponential (u, v))).hasSum hs.hasSum
  have he : ∀ m : ℕ,
      (innerSL ℂ (jointExponential (u, v)))
          ((tmsvCoefficient lam m : ℂ) • ket (m, m)) =
        (Real.sqrt (1 - lam ^ 2) : ℂ) *
          (((lam : ℂ) * star u * star v) ^ m / (m.factorial : ℂ)) := by
    intro m
    simp only [innerSL_apply_apply, inner_smul_right, inner_ket,
      jointExponential, fock_product_apply, exponential_vector_apply,
      exponential_coefficient_mul, star_div₀, star_pow, star_mul,
      tmsvCoefficient, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.star_def, map_natCast]
    ring
  simp only [he] at hi
  have hh := (NormedSpace.expSeries_div_hasSum_exp
    ((lam : ℂ) * star u * star v)).mul_left (Real.sqrt (1 - lam ^ 2) : ℂ)
  rw [← Complex.exp_eq_exp_ℂ] at hh
  exact hi.unique hh

/-- Reversing the inner product uses the same positive Schmidt coefficients. -/
theorem tmsv_inner_joint_exponential (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1)
    (u v : ℂ) :
    inner ℂ (schmidtVector (tmsvCoefficient lam)) (jointExponential (u, v)) =
      (Real.sqrt (1 - lam ^ 2) : ℂ) * Complex.exp ((lam : ℂ) * u * v) := by
  rw [← inner_conj_symm, joint_exponential_inner_tmsv lam h0 h1]
  simp [← Complex.exp_conj, Complex.star_def]

end Inflation.Bosonic

end

end

section


/-! A convergent Hilbert-valued Gaussian representation of the original TMSV.
This is an equality with the existing Schmidt series. The integral is in the
original Hilbert space and has an explicit integrable Gaussian norm. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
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

end Inflation.Bosonic

end

end

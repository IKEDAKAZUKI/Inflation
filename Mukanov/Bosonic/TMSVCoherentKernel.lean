import Mukanov.Bosonic.ExponentialProducts
import Mukanov.Bosonic.TensorObservables
import Mukanov.Bosonic.DisplacementContinuity
import Mukanov.Bosonic.ComplexPlaneGaussian

/-! Coherent kernels of the original infinite-support TMSV vector.
The coefficient series, norm, and inner products refer to the existing Fock
representation and the existing `tmsvCoefficient`. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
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

end Mukanov.Bosonic

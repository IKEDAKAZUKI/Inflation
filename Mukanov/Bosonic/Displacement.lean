import Mukanov.Bosonic.ExponentialTotality
import Mathlib.Analysis.Normed.Operator.Extend

/-! Actual Fock displacement, constructed from the proved total exponential
family. No unitary, Gram-preservation or totality field is assumed. -/
noncomputable section
namespace Mukanov.Bosonic
open Filter Topology InnerProductSpace

/-- Non-normalized exponential-vector displacement multiplier. -/
def displacementMultiplier (α z : ℂ) : ℂ :=
  Complex.exp (-star α * α / 2 - star α * z)

def displacedExponential (α z : ℂ) : FockSpace ℕ :=
  displacementMultiplier α z • exponentialVector (z + α)

lemma displaced_exponential_inner (α w z : ℂ) :
    inner ℂ (displacedExponential α w) (displacedExponential α z) =
      inner ℂ (exponentialVector w) (exponentialVector z) := by
  simp only [displacedExponential, inner_smul_left, inner_smul_right,
    exponential_vector_inner, displacementMultiplier]
  rw [← Complex.exp_conj]
  simp only [map_sub, map_neg, map_div₀, map_mul, star_star, map_ofNat]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [starRingEnd_apply, star_star, star_add]
  ring

/-- The literal finite linear combination of the existing Fock vectors. -/
def exponentialSynthesis : (ℂ →₀ ℂ) →ₗ[ℂ] FockSpace ℕ :=
  Finsupp.linearCombination ℂ exponentialVector

def displacementSynthesis (α : ℂ) : (ℂ →₀ ℂ) →ₗ[ℂ] FockSpace ℕ :=
  Finsupp.linearCombination ℂ (displacedExponential α)

lemma exponential_synthesis_dense : DenseRange exponentialSynthesis := by
  have h : (LinearMap.range exponentialSynthesis).topologicalClosure = ⊤ := by
    simpa only [exponentialSynthesis, Finsupp.range_linearCombination] using
      exponential_vector_total
  rw [denseRange_iff_closure_range]
  change closure (↑(LinearMap.range exponentialSynthesis) : Set (FockSpace ℕ)) = Set.univ
  rw [← Submodule.topologicalClosure_coe, h]
  rfl

lemma displacement_synthesis_inner (α : ℂ) (a b : ℂ →₀ ℂ) :
    inner ℂ (displacementSynthesis α a) (displacementSynthesis α b) =
      inner ℂ (exponentialSynthesis a) (exponentialSynthesis b) := by
  simp only [displacementSynthesis, exponentialSynthesis,
    Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, displaced_exponential_inner]

lemma displacement_synthesis_norm (α : ℂ) (a : ℂ →₀ ℂ) :
    ‖displacementSynthesis α a‖ = ‖exponentialSynthesis a‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ,
    displacement_synthesis_inner]


/-- The actual bounded operator on the original infinite-dimensional Fock space. -/
def displacement (α : ℂ) : FockOperator ℕ :=
  (displacementSynthesis α).extendOfNorm exponentialSynthesis

theorem displacement_exponential (α z : ℂ) :
    displacement α (exponentialVector z) = displacedExponential α z := by
  have h := LinearMap.extendOfNorm_eq (f := displacementSynthesis α)
    exponential_synthesis_dense ⟨1, fun a => by
      rw [one_mul, displacement_synthesis_norm]⟩ (Finsupp.single z 1)
  simpa [displacement, exponentialSynthesis, displacementSynthesis] using h

theorem displacement_norm_le (α : ℂ) (x : FockSpace ℕ) :
    ‖displacement α x‖ ≤ ‖x‖ := by
  simpa only [one_mul, displacement] using LinearMap.norm_extendOfNorm_apply_le
    (f := displacementSynthesis α) exponential_synthesis_dense 1
    (fun a => by rw [one_mul, displacement_synthesis_norm]) x

/-- Equality of continuous linear maps is determined by this proved total family. -/
theorem fock_operator_ext_exponential (A B : FockOperator ℕ)
    (h : ∀ z, A (exponentialVector z) = B (exponentialVector z)) : A = B := by
  apply ContinuousLinearMap.ext
  intro x
  refine exponential_synthesis_dense.induction_on x
    (isClosed_eq A.continuous B.continuous) ?_
  intro a
  simp only [exponentialSynthesis, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, map_smul, h]

end Mukanov.Bosonic

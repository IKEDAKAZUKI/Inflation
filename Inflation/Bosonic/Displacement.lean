import Inflation.Bosonic.ExponentialVectors
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.MetricSpace.Equicontinuity

section


/-! Actual Fock displacement, constructed from the proved total exponential
family. No unitary, Gram-preservation or totality field is assumed. -/
noncomputable section
namespace Inflation.Bosonic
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

end Inflation.Bosonic

end

end

section


/-! Unitarity and the Weyl cocycle for the actual Fock displacement. -/
noncomputable section
namespace Inflation.Bosonic
open InnerProductSpace

def displacementPhase (α β : ℂ) : ℂ :=
  Complex.exp ((α * star β - star α * β) / 2)

lemma displacement_multiplier_cocycle (α β z : ℂ) :
    displacementMultiplier β z * displacementMultiplier α (z + β) =
      displacementPhase α β * displacementMultiplier (α + β) z := by
  simp only [displacementMultiplier, displacementPhase, ← Complex.exp_add, star_add]
  congr 1
  ring

@[simp] theorem displacement_zero : displacement 0 = ContinuousLinearMap.id ℂ (FockSpace ℕ) := by
  apply fock_operator_ext_exponential
  intro z
  simp [displacement_exponential, displacedExponential, displacementMultiplier]

/-- The correct projective composition law, as an equality of actual bounded maps. -/
theorem displacement_comp (α β : ℂ) :
    (displacement α).comp (displacement β) =
      displacementPhase α β • displacement (α + β) := by
  apply fock_operator_ext_exponential
  intro z
  simp only [ContinuousLinearMap.comp_apply, displacement_exponential,
    displacedExponential, map_smul, smul_apply, smul_smul]
  rw [displacement_multiplier_cocycle]
  congr 1
  ring

@[simp] theorem displacement_left_inverse (α : ℂ) (x : FockSpace ℕ) :
    displacement (-α) (displacement α x) = x := by
  have h := congrArg (fun A : FockOperator ℕ => A x) (displacement_comp (-α) α)
  simpa [displacementPhase, mul_comm] using h

@[simp] theorem displacement_right_inverse (α : ℂ) (x : FockSpace ℕ) :
    displacement α (displacement (-α) x) = x := by
  simpa using displacement_left_inverse (-α) x

theorem displacement_norm (α : ℂ) (x : FockSpace ℕ) :
    ‖displacement α x‖ = ‖x‖ := by
  apply le_antisymm (displacement_norm_le α x)
  have h := displacement_norm_le (-α) (displacement α x)
  simpa using h

/-- A constructed unitary, not a unitary-realization assumption. -/
def displacementUnitary (α : ℂ) : FockSpace ℕ ≃ₗᵢ[ℂ] FockSpace ℕ where
  toLinearEquiv :=
    { (displacement α).toLinearMap with
      invFun := displacement (-α)
      left_inv := displacement_left_inverse α
      right_inv := displacement_right_inverse α }
  norm_map' := displacement_norm α

@[simp] theorem displacement_unitary_apply (α : ℂ) (x : FockSpace ℕ) :
    displacementUnitary α x = displacement α x := rfl

theorem displacement_inner (α : ℂ) (x y : FockSpace ℕ) :
    inner ℂ (displacement α x) (displacement α y) = inner ℂ x y :=
  (displacementUnitary α).inner_map_map x y

theorem displacement_vacuum (α : ℂ) :
    displacement α (ket 0) = displacementMultiplier α 0 • exponentialVector α := by
  rw [← exponential_vector_zero, displacement_exponential]
  simp only [displacedExponential, zero_add]

end Inflation.Bosonic

end

end

section


/-! Strong continuity; no false operator-norm continuity claim. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace

/-- Hilbert-norm continuity is derived from the already proved kernel. -/
theorem exponential_vector_continuous : Continuous exponentialVector := by
  apply continuous_iff_continuousAt.mpr
  intro w
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hs : Continuous (fun z : ℂ => ‖exponentialVector z - exponentialVector w‖ ^ 2) := by
    simp_rw [@norm_sub_sq ℂ, exponential_vector_norm_sq, exponential_vector_inner]
    fun_prop
  have h := (Real.continuous_sqrt.comp hs).continuousAt (x := w)
  simp only [ContinuousAt, Function.comp_def, Real.sqrt_sq (norm_nonneg _),
    sub_self, norm_zero] at h
  norm_num at h
  exact h

lemma displaced_exponential_continuous (z : ℂ) : Continuous (fun α => displacedExponential α z) := by
  unfold displacedExponential displacementMultiplier
  exact (by fun_prop : Continuous (fun α : ℂ =>
    Complex.exp (-star α * α / 2 - star α * z))).smul
      (exponential_vector_continuous.comp (continuous_const.add continuous_id))

lemma displacement_synthesis_continuous (a : ℂ →₀ ℂ) :
    Continuous (fun α => displacement α (exponentialSynthesis a)) := by
  simp only [exponentialSynthesis, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, map_smul, displacement_exponential]
  apply continuous_finsetSum
  intro z _
  exact (continuous_const : Continuous (fun _ : ℂ => a z)).smul
    (displaced_exponential_continuous z)

/-- Uniform equicontinuity in the vector argument, not in the amplitude. -/
lemma displacement_equicontinuous :
    Equicontinuous (fun α : ℂ => (displacement α : FockSpace ℕ → FockSpace ℕ)) := by
  apply Metric.equicontinuous_of_continuity_modulus (fun r : ℝ => r) tendsto_id
  intro x y α
  simp only [dist_eq_norm, ← map_sub, displacement_norm, le_refl]

/-- The constructed unitary representation is strongly continuous on EVERY
Fock vector, with no finite-support or finite-energy assumption. -/
theorem displacement_strongly_continuous (x : FockSpace ℕ) :
    Continuous (fun α : ℂ => displacement α x) := by
  apply continuous_iff_continuousAt.mpr
  intro α
  refine exponential_synthesis_dense.induction_on x
    (displacement_equicontinuous.isClosed_setOfPred_tendsto (displacement α).continuous) ?_
  intro a
  exact (displacement_synthesis_continuous a).continuousAt

end Inflation.Bosonic

end

end

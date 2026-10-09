import Inflation.Bosonic.TMSVGaussianIntegral

/-! Construction of bounded Hilbert unitaries from a proved coherent Gram law.
Each application must prove its target kernel and totality in the existing Fock
space. This extension theorem introduces no model-specific existence axiom. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace

/-- Finite synthesis in the original total product-exponential family. -/
def jointExponentialSynthesis : ((ℂ × ℂ) →₀ ℂ) →ₗ[ℂ] FockSpace (ℕ × ℕ) :=
  Finsupp.linearCombination ℂ jointExponential

lemma joint_exponential_synthesis_dense : DenseRange jointExponentialSynthesis := by
  have h : (LinearMap.range jointExponentialSynthesis).topologicalClosure = ⊤ := by
    simpa only [jointExponentialSynthesis, Finsupp.range_linearCombination] using
      joint_exponential_total
  rw [denseRange_iff_closure_range]
  change closure (↑(LinearMap.range jointExponentialSynthesis) :
    Set (FockSpace (ℕ × ℕ))) = Set.univ
  rw [← Submodule.topologicalClosure_coe, h]
  rfl

lemma joint_operator_ext_exponential (A B : FockOperator (ℕ × ℕ))
    (h : ∀ p, A (jointExponential p) = B (jointExponential p)) : A = B := by
  apply ContinuousLinearMap.ext
  intro x
  refine joint_exponential_synthesis_dense.induction_on x
    (isClosed_eq A.continuous B.continuous) ?_
  intro a
  simp only [jointExponentialSynthesis, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, map_smul, h]

/-- A family-specific finite linear synthesis. -/
def coherentFamilySynthesis (f : ℂ × ℂ → FockSpace (ℕ × ℕ)) :
    ((ℂ × ℂ) →₀ ℂ) →ₗ[ℂ] FockSpace (ℕ × ℕ) :=
  Finsupp.linearCombination ℂ f

lemma coherent_family_synthesis_inner (f : ℂ × ℂ → FockSpace (ℕ × ℕ))
    (h : ∀ p q, inner ℂ (f p) (f q) = inner ℂ (jointExponential p) (jointExponential q))
    (a b : (ℂ × ℂ) →₀ ℂ) :
    inner ℂ (coherentFamilySynthesis f a) (coherentFamilySynthesis f b) =
      inner ℂ (jointExponentialSynthesis a) (jointExponentialSynthesis b) := by
  simp only [coherentFamilySynthesis, jointExponentialSynthesis,
    Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, h]

lemma coherent_family_synthesis_norm (f : ℂ × ℂ → FockSpace (ℕ × ℕ))
    (h : ∀ p q, inner ℂ (f p) (f q) = inner ℂ (jointExponential p) (jointExponential q))
    (a : (ℂ × ℂ) →₀ ℂ) :
    ‖coherentFamilySynthesis f a‖ = ‖jointExponentialSynthesis a‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ,
    coherent_family_synthesis_inner f h]

/-- Continuous extension from the proved dense original family. -/
def coherentFamilyLift (f : ℂ × ℂ → FockSpace (ℕ × ℕ)) : FockOperator (ℕ × ℕ) :=
  (coherentFamilySynthesis f).extendOfNorm jointExponentialSynthesis

lemma coherent_family_lift_synthesis (f : ℂ × ℂ → FockSpace (ℕ × ℕ))
    (h : ∀ p q, inner ℂ (f p) (f q) = inner ℂ (jointExponential p) (jointExponential q))
    (a : (ℂ × ℂ) →₀ ℂ) :
    coherentFamilyLift f (jointExponentialSynthesis a) = coherentFamilySynthesis f a :=
  LinearMap.extendOfNorm_eq (f := coherentFamilySynthesis f)
    joint_exponential_synthesis_dense
      ⟨1, fun b => by rw [one_mul, coherent_family_synthesis_norm f h]⟩ a

lemma coherent_family_lift_exponential (f : ℂ × ℂ → FockSpace (ℕ × ℕ))
    (h : ∀ p q, inner ℂ (f p) (f q) = inner ℂ (jointExponential p) (jointExponential q))
    (p : ℂ × ℂ) : coherentFamilyLift f (jointExponential p) = f p := by
  simpa [jointExponentialSynthesis, coherentFamilySynthesis] using
    coherent_family_lift_synthesis f h (Finsupp.single p 1)

lemma coherent_family_lift_norm (f : ℂ × ℂ → FockSpace (ℕ × ℕ))
    (h : ∀ p q, inner ℂ (f p) (f q) = inner ℂ (jointExponential p) (jointExponential q))
    (x : FockSpace (ℕ × ℕ)) : ‖coherentFamilyLift f x‖ = ‖x‖ := by
  refine joint_exponential_synthesis_dense.induction_on x
    (isClosed_eq ((coherentFamilyLift f).continuous.norm) continuous_norm) ?_
  intro a
  rw [coherent_family_lift_synthesis f h, coherent_family_synthesis_norm f h]

/-- Norm preservation on the entire Hilbert space is a proved extension property. -/
def coherentFamilyIsometry (f : ℂ × ℂ → FockSpace (ℕ × ℕ))
    (h : ∀ p q, inner ℂ (f p) (f q) = inner ℂ (jointExponential p) (jointExponential q)) :
    FockSpace (ℕ × ℕ) →ₗᵢ[ℂ] FockSpace (ℕ × ℕ) where
  toLinearMap := (coherentFamilyLift f).toLinearMap
  norm_map' := coherent_family_lift_norm f h

lemma coherent_family_isometry_surjective (f : ℂ × ℂ → FockSpace (ℕ × ℕ))
    (h : ∀ p q, inner ℂ (f p) (f q) = inner ℂ (jointExponential p) (jointExponential q))
    (ht : (Submodule.span ℂ (Set.range f)).topologicalClosure = ⊤) :
    Function.Surjective (coherentFamilyIsometry f h) := by
  let V := coherentFamilyIsometry f h
  have hspan : Submodule.span ℂ (Set.range f) ≤ LinearMap.range V.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p, rfl⟩
    exact ⟨jointExponential p, coherent_family_lift_exponential f h p⟩
  have hc : IsClosed (LinearMap.range V.toLinearMap : Set (FockSpace (ℕ × ℕ))) :=
    V.isometry.isClosedEmbedding.isClosed_range
  have hh := (Submodule.span ℂ (Set.range f)).topologicalClosure_minimal hspan hc
  rw [ht] at hh
  intro x
  exact hh (show x ∈ (⊤ : Submodule ℂ (FockSpace (ℕ × ℕ))) from trivial)

/-- Unitarity follows from the kernel and totality proofs supplied by a construction. -/
def coherentFamilyUnitary (f : ℂ × ℂ → FockSpace (ℕ × ℕ))
    (h : ∀ p q, inner ℂ (f p) (f q) = inner ℂ (jointExponential p) (jointExponential q))
    (ht : (Submodule.span ℂ (Set.range f)).topologicalClosure = ⊤) :
    FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ) :=
  LinearIsometryEquiv.ofSurjective (coherentFamilyIsometry f h)
    (coherent_family_isometry_surjective f h ht)

@[simp] lemma coherent_family_unitary_exponential (f : ℂ × ℂ → FockSpace (ℕ × ℕ))
    (h : ∀ p q, inner ℂ (f p) (f q) = inner ℂ (jointExponential p) (jointExponential q))
    (ht : (Submodule.span ℂ (Set.range f)).topologicalClosure = ⊤) (p : ℂ × ℂ) :
    coherentFamilyUnitary f h ht (jointExponential p) = f p :=
  coherent_family_lift_exponential f h p

end Inflation.Bosonic

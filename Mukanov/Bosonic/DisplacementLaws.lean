import Mukanov.Bosonic.Displacement

/-! Unitarity and the Weyl cocycle for the actual Fock displacement. -/
noncomputable section
namespace Mukanov.Bosonic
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

end Mukanov.Bosonic

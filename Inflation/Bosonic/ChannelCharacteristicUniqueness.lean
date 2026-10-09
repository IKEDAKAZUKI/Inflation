import Inflation.Bosonic.CharacteristicUniqueness
import Inflation.Bosonic.ReferenceBlocks

/-! The local characteristic action identifies the entire actual channel,
INCLUDING every reference extension. Tensor uniqueness follows from the
product compatibility, complex polarization and trace-norm matrix-unit density.
It is not a covariance-level equality or an assumed tensor uniqueness field.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open InnerProductSpace FockTraceClass
namespace FockChannel

/-- Two genuine tensor extensions with the same local map coincide everywhere. -/
theorem tensor_eq_of_map_eq {ι μ : Type} (C D : FockChannel ι μ) (h : C.map = D.map)
    (κ : Type) : C.tensor κ = D.tensor κ := by
  have hp (B : FockChannel ι μ) (y z : FockSpace κ) (T : FockTraceClass ι) :
      B.tensor κ (rightCrossProduct y z T) = rightCrossProduct y z (B.map T) := by
    simp only [right_cross_product_polarization, map_smul, map_add, map_sub, B.tensor_product]
  apply trace_map_ext_matrix_units
  rintro ⟨a,r⟩ ⟨b,s⟩
  have he : rankOneOp (ket (a,r)) (ket (b,s)) =
      rightCrossProduct (ket r) (ket s) (rankOneOp (ket a) (ket b)) := by
    simp only [right_cross_product_rankOne, fock_product_kets]
  rw [he, hp C, hp D, h]

/-- Equality of local maps forces equality of the full channel structures. -/
theorem eq_of_map_eq {ι μ : Type} (C D : FockChannel ι μ) (h : C.map = D.map) : C = D := by
  have ht : C.tensor = D.tensor := funext (tensor_eq_of_map_eq C D h)
  cases C
  cases D
  cases h
  cases ht
  rfl

/-- Literal all-input Weyl trace action identifies the full channel, on ALL
reference spaces. No input state, energy, Gaussianity or centering restrictions. -/
theorem eq_of_actual_weyl_action (C D : FockChannel ℕ ℕ)
    (h : ∀ T : FockTraceClass ℕ, ∀ ξ : WeylSpace,
      fockTrace ((C.map T).val * weyl ξ) = fockTrace ((D.map T).val * weyl ξ)) : C = D := by
  apply eq_of_map_eq C D
  apply ContinuousLinearMap.ext
  intro T
  apply actual_weyl_characteristic_injective
  funext ξ
  exact h T ξ

end FockChannel
end Inflation.Bosonic

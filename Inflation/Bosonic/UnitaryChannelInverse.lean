import Inflation.Bosonic.OneModeImplementation

/-! Actual inverse conjugations and full-reference EB equivalence. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open FockTraceClass

lemma channel_comp_assoc {ι μ ν κ : Type}
    (E : FockChannel ν κ) (D : FockChannel μ ν) (C : FockChannel ι μ) :
    (E.comp D).comp C = E.comp (D.comp C) := by
  apply FockChannel.eq_of_map_eq
  rfl

@[simp] lemma channel_comp_identity {ι μ : Type} (C : FockChannel ι μ) :
    C.comp (FockChannel.identity ι) = C := by
  apply FockChannel.eq_of_map_eq
  rfl

@[simp] lemma channel_identity_comp {ι μ : Type} (C : FockChannel ι μ) :
    (FockChannel.identity μ).comp C = C := by
  apply FockChannel.eq_of_map_eq
  rfl

theorem implemented_channel_inverse (U : OneFockUnitary) :
    (implementedOneChannel U.symm).comp (implementedOneChannel U) =
      FockChannel.identity ℕ := by
  apply FockChannel.eq_of_map_eq
  apply trace_map_ext_matrix_units
  intro i j
  simp only [FockChannel.comp,ContinuousLinearMap.comp_apply,implementedOneChannel,
    isometryFockChannel,isometryPush_rankOne,LinearIsometryEquiv.coe_toLinearIsometry,
    U.symm_apply_apply,FockChannel.identity,ContinuousLinearMap.id_apply]

theorem eb_iff_unitary_preparation (C : FockChannel ℕ ℕ) (U : OneFockUnitary) :
    (C.comp (implementedOneChannel U)).IsEntanglementBreaking ↔ C.IsEntanglementBreaking := by
  constructor
  · intro h
    have hh := FockChannel.eb_preprocessing (C.comp (implementedOneChannel U))
      (implementedOneChannel U.symm) h
    have hi := implemented_channel_inverse U.symm
    simp only [LinearIsometryEquiv.symm_symm] at hi
    rw [channel_comp_assoc,hi,channel_comp_identity] at hh
    exact hh
  · exact FockChannel.eb_preprocessing C (implementedOneChannel U)

theorem eb_iff_unitary_output (C : FockChannel ℕ ℕ) (U : OneFockUnitary) :
    ((implementedOneChannel U).comp C).IsEntanglementBreaking ↔ C.IsEntanglementBreaking := by
  constructor
  · intro h
    have hh := FockChannel.eb_postprocessing (implementedOneChannel U.symm)
      ((implementedOneChannel U).comp C) h
    rw [← channel_comp_assoc,implemented_channel_inverse,channel_identity_comp] at hh
    exact hh
  · exact FockChannel.eb_postprocessing (implementedOneChannel U) C

end Inflation.Bosonic

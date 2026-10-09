import Inflation.Bosonic.LocalChannels

/-! Jordan decomposition proves self-adjoint trace-norm contraction for
actual positive trace-preserving maps. Complete positivity is not assumed
as an extra norm law, and no Gaussian input restriction is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open scoped ComplexOrder CStarAlgebra NonUnitalContinuousFunctionalCalculus
open FockTraceClass

/-- A positive trace-preserving map preserves the original trace norm on
positive trace-class operators. -/
theorem positive_map_norm_eq {ι μ : Type*}
    (F : FockTraceClass ι →L[ℂ] FockTraceClass μ)
    (hp : ∀ T,0≤T.val → 0≤(F T).val)
    (ht : ∀ T,FockTraceClass.trace (F T)=FockTraceClass.trace T)
    (T : FockTraceClass ι) (hT : 0≤T.val) : ‖F T‖=‖T‖ := by
  have h := ht T
  change fockTrace (F T).val=fockTrace T.val at h
  rw [positive_trace_eq_norm _ (hp T hT) (F T).property,
    positive_trace_eq_norm _ hT T.property] at h
  exact Complex.ofReal_injective h

/-- Actual self-adjoint trace-class inputs have self-adjoint outputs and
contract in trace norm, from the genuine CFC positive and negative parts. -/
theorem positive_map_selfadjoint_contraction {ι μ : Type*}
    (F : FockTraceClass ι →L[ℂ] FockTraceClass μ)
    (hp : ∀ T,0≤T.val → 0≤(F T).val)
    (ht : ∀ T,FockTraceClass.trace (F T)=FockTraceClass.trace T)
    (T : FockTraceClass ι) (hT : IsSelfAdjoint T.val) :
    IsSelfAdjoint (F T).val ∧ ‖F T‖≤‖T‖ := by
  have hj := selfadjoint_jordan_trace_class T.val hT T.property
  let P : FockTraceClass ι := ⟨T.val⁺,hj.1⟩
  let N : FockTraceClass ι := ⟨T.val⁻,hj.2⟩
  have hP : 0≤P.val := CFC.posPart_nonneg T.val
  have hN : 0≤N.val := CFC.negPart_nonneg T.val
  have he : T=P-N := by
    apply Subtype.ext
    exact (CFC.posPart_sub_negPart T.val hT).symm
  have hf : F T=F P-F N := by rw [he,map_sub]
  have hn : ‖T‖=‖P‖+‖N‖ := (selfadjoint_trace_jordan T.val hT T.property).2.2
  constructor
  · rw [hf,val_sub]
    exact (hp P hP).isSelfAdjoint.sub (hp N hN).isSelfAdjoint
  · rw [hf]
    calc
      ‖F P-F N‖ ≤ ‖F P‖+‖F N‖ := norm_sub_le _ _
      _ = ‖P‖+‖N‖ := by rw [positive_map_norm_eq F hp ht P hP,positive_map_norm_eq F hp ht N hN]
      _ = ‖T‖ := hn.symm

namespace FockChannel

theorem tensor_selfadjoint_contraction {ι μ κ : Type} (C : FockChannel ι μ)
    (T : FockTraceClass (ι × κ)) (hT : IsSelfAdjoint T.val) :
    IsSelfAdjoint (C.tensor κ T).val ∧ ‖C.tensor κ T‖≤‖T‖ :=
  positive_map_selfadjoint_contraction (C.tensor κ) (C.tensor_positive κ) (C.tensor_trace κ) T hT

theorem map_selfadjoint_contraction {ι μ : Type} (C : FockChannel ι μ)
    (T : FockTraceClass ι) (hT : IsSelfAdjoint T.val) :
    IsSelfAdjoint (C.map T).val ∧ ‖C.map T‖≤‖T‖ :=
  positive_map_selfadjoint_contraction C.map C.positive C.trace_preserving T hT

end FockChannel
end Inflation.Bosonic

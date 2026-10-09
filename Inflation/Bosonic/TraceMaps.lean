import Inflation.Bosonic.NuclearSeries

/-! Bounded maps on the actual Banach trace class, including rectangular
sandwiches and isometric Schrödinger pushforward. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal CStarAlgebra NonUnitalContinuousFunctionalCalculus

/-- The two-sided ideal estimate also holds between different Hilbert spaces. -/
theorem fock_trace_class_rectangular_ideal {ι κ : Type*}
    (A : FockSpace ι →L[ℂ] FockSpace κ) (T : FockOperator ι)
    (B : FockSpace κ →L[ℂ] FockSpace ι) (ht : IsFockTraceClass T) :
    IsFockTraceClass ((A.comp T).comp B) ∧
    fockTraceNorm ((A.comp T).comp B)≤‖A‖*fockTraceNorm T*‖B‖ := by
  obtain ⟨P,Q,hP,hQ,hT,hbudget⟩ := trace_class_hs_factorization T ht
  have hp := hs_right_ideal P A.adjoint hP
  have hq := hs_right_ideal Q B hQ
  have hs := hs_product_trace_class_norm (P.comp A.adjoint) (Q.comp B) hp.1 hq.1
  have he : (P.comp A.adjoint).adjoint.comp (Q.comp B)=(A.comp T).comp B := by
    rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,hT]
    rfl
  rw [he] at hs
  refine ⟨hs.1,?_⟩
  have hb := mul_le_mul hp.2 hq.2 (hs_norm_nonneg _) (mul_nonneg (hs_norm_nonneg _) (norm_nonneg _))
  rw [ContinuousLinearMap.adjoint.norm_map] at hb
  calc
    _ ≤ fockHSNorm (P.comp A.adjoint)*fockHSNorm (Q.comp B) := hs.2
    _ ≤ (fockHSNorm P*‖A‖)*(fockHSNorm Q*‖B‖) := hb
    _ = ‖A‖*(fockHSNorm P*fockHSNorm Q)*‖B‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbudget (norm_nonneg A)) (norm_nonneg B)

namespace FockTraceClass

/-- A T B, with the output trace-class domain and operator-norm bound derived. -/
def sandwich {ι κ : Type*} (A : FockSpace ι →L[ℂ] FockSpace κ)
    (B : FockSpace κ →L[ℂ] FockSpace ι) : FockTraceClass ι →L[ℂ] FockTraceClass κ :=
  ({toFun := fun T=>⟨(A.comp T.val).comp B,(fock_trace_class_rectangular_ideal A T.val B T.property).1⟩,
    map_add' := by
      intro T S
      apply Subtype.ext
      change (A.comp (T.val+S.val)).comp B=(A.comp T.val).comp B+(A.comp S.val).comp B
      apply ContinuousLinearMap.ext
      intro x
      simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,map_add],
    map_smul' := by
      intro z T
      apply Subtype.ext
      change (A.comp (z • T.val)).comp B=z • (A.comp T.val).comp B
      apply ContinuousLinearMap.ext
      intro x
      simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,map_smul]} :
    FockTraceClass ι →ₗ[ℂ] FockTraceClass κ).mkContinuous (‖A‖*‖B‖) (by
      intro T
      change fockTraceNorm ((A.comp T.val).comp B)≤(‖A‖*‖B‖)*fockTraceNorm T.val
      exact (fock_trace_class_rectangular_ideal A T.val B T.property).2.trans_eq (by ring))

@[simp] theorem sandwich_val {ι κ : Type*} (A : FockSpace ι →L[ℂ] FockSpace κ)
    (B : FockSpace κ →L[ℂ] FockSpace ι) (T : FockTraceClass ι) :
    (sandwich A B T).val=(A.comp T.val).comp B := rfl

lemma sandwich_norm_le {ι κ : Type*} (A : FockSpace ι →L[ℂ] FockSpace κ)
    (B : FockSpace κ →L[ℂ] FockSpace ι) (T : FockTraceClass ι) :
    ‖sandwich A B T‖≤‖A‖*‖T‖*‖B‖ :=
  (fock_trace_class_rectangular_ideal A T.val B T.property).2

@[simp] theorem sandwich_rankOne {ι κ : Type*} (A : FockSpace ι →L[ℂ] FockSpace κ)
    (B : FockSpace κ →L[ℂ] FockSpace ι) (u v : FockSpace ι) :
    sandwich A B (rankOneOp u v)=rankOneOp (A u) (B.adjoint v) := by
  apply Subtype.ext
  change (A.comp (rankOne ℂ u v)).comp B=rankOne ℂ (A u) (B.adjoint v)
  rw [comp_rankOne,rankOne_comp]

lemma sandwich_nonneg {ι κ : Type*} (A : FockSpace ι →L[ℂ] FockSpace κ)
    (T : FockTraceClass ι) (hT : 0≤T.val) : 0≤(sandwich A A.adjoint T).val := by
  apply (ContinuousLinearMap.nonneg_iff_isPositive _).mpr
  exact ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hT).conj_adjoint A

def isometryPush {ι κ : Type*} (V : FockSpace ι →ₗᵢ[ℂ] FockSpace κ) :
    FockTraceClass ι →L[ℂ] FockTraceClass κ := sandwich V.toContinuousLinearMap V.toContinuousLinearMap.adjoint

@[simp] theorem isometryPush_rankOne {ι κ : Type*} (V : FockSpace ι →ₗᵢ[ℂ] FockSpace κ)
    (u v : FockSpace ι) : isometryPush V (rankOneOp u v)=rankOneOp (V u) (V v) := by
  simp only [isometryPush,sandwich_rankOne,ContinuousLinearMap.adjoint_adjoint]
  rfl

/-- Trace preservation for EVERY trace-class input of an actual isometry. -/
theorem isometryPush_trace {ι κ : Type*} (V : FockSpace ι →ₗᵢ[ℂ] FockSpace κ)
    (T : FockTraceClass ι) : trace (isometryPush V T)=trace T := by
  obtain ⟨u,v,hs,hb,hT⟩ := fock_trace_class_nuclear_series T
  have hleft := (trace.comp (isometryPush V)).hasSum hT
  have hright := trace.hasSum hT
  have he : ∀ i,trace (isometryPush V (rankOneOp (u i) (v i)))=trace (rankOneOp (u i) (v i)) := by
    intro i
    rw [isometryPush_rankOne,rankOneOp_trace,rankOneOp_trace,V.inner_map_map]
  simp only [ContinuousLinearMap.comp_apply,he] at hleft
  exact hleft.unique hright

end FockTraceClass

/-- A genuine density output on the dilated space; reduction is separate. -/
def isometryPushDensity {ι κ : Type*} (V : FockSpace ι →ₗᵢ[ℂ] FockSpace κ)
    (rho : FockDensity ι) : FockDensity κ where
  operator := (FockTraceClass.isometryPush V (FockTraceClass.ofDensity rho)).val
  traceClass := (FockTraceClass.isometryPush V (FockTraceClass.ofDensity rho)).property
  positive := FockTraceClass.sandwich_nonneg _ _ rho.positive
  trace_one := (FockTraceClass.isometryPush_trace V (FockTraceClass.ofDensity rho)).trans rho.trace_one

end Inflation.Bosonic

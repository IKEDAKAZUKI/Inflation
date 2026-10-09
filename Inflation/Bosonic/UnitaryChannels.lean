import Inflation.Bosonic.TraceDomain
import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap

/-! Actual Hilbert-space unitary channels on the domain-safe trace-class
operators. Unitary implementation is an actual linear isometric equivalence,
not an assumed covariance-channel correspondence. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal CStarAlgebra NonUnitalContinuousFunctionalCalculus

/-- The source and target are actual bounded operators, and this is actual
unitary conjugation. Its restriction to density operators is constructed below. -/
def fockUnitaryChannel {ι κ : Type*} (U : FockSpace ι ≃ₗᵢ[ℂ] FockSpace κ) :
    FockOperator ι ≃⋆ₐ[ℂ] FockOperator κ := U.conjStarAlgEquiv

@[simp] lemma fock_unitary_channel_apply {ι κ : Type*}
    (U : FockSpace ι ≃ₗᵢ[ℂ] FockSpace κ) (T : FockOperator ι) (x : FockSpace κ) :
    fockUnitaryChannel U T x=U (T (U.symm x)) := rfl

/-- The actual star homomorphism is completely positive at every finite
matrix amplification, using mathlib's operator-algebra CP definition. -/
def fockUnitaryCP {ι κ : Type*} (U : FockSpace ι ≃ₗᵢ[ℂ] FockSpace κ) :
    FockOperator ι →CP FockOperator κ :=
  CompletelyPositiveMapClass.toCompletelyPositiveLinearMap (fockUnitaryChannel U)

@[simp] theorem fock_unitary_cp_eq {ι κ : Type*}
    (U : FockSpace ι ≃ₗᵢ[ℂ] FockSpace κ) (T : FockOperator ι) :
    fockUnitaryCP U T=fockUnitaryChannel U T := rfl

/-- Positive square-root uniqueness gives covariance of the ACTUAL absolute value. -/
theorem fock_unitary_absolute_value {ι κ : Type*}
    (U : FockSpace ι ≃ₗᵢ[ℂ] FockSpace κ) (T : FockOperator ι) :
    CFC.abs (fockUnitaryChannel U T)=fockUnitaryChannel U (CFC.abs T) := by
  rw [CFC.abs,CFC.sqrt_eq_iff _ _ (star_mul_self_nonneg _)
    (map_nonneg (fockUnitaryChannel U) (CFC.abs_nonneg T))]
  rw [← map_mul,CFC.abs_mul_abs,map_mul,map_star]

/-- Pull the canonical output basis back along the ACTUAL unitary. -/
def unitaryPullbackBasis {ι κ : Type*} (U : FockSpace ι ≃ₗᵢ[ℂ] FockSpace κ) :
    HilbertBasis κ ℂ (FockSpace ι) := HilbertBasis.ofRepr (U.trans (fockBasis κ).repr)

@[simp] lemma unitary_pullback_basis_apply {ι κ : Type*}
    (U : FockSpace ι ≃ₗᵢ[ℂ] FockSpace κ) (j : κ) :
    unitaryPullbackBasis U j=U.symm (ket j) := rfl

lemma unitary_diagonal {ι κ : Type*}
    (U : FockSpace ι ≃ₗᵢ[ℂ] FockSpace κ) (T : FockOperator ι) (j : κ) :
    inner ℂ (ket j) (fockUnitaryChannel U T (ket j))=
      inner ℂ (unitaryPullbackBasis U j) (T (unitaryPullbackBasis U j)) := by
  simpa only [unitary_pullback_basis_apply,fock_unitary_channel_apply,U.apply_symm_apply] using
    U.inner_map_map (U.symm (ket j)) (T (U.symm (ket j)))

/-- Membership AND norm invariance, without presupposing a Banach trace-class API. -/
theorem fock_unitary_trace_class {ι κ : Type*}
    (U : FockSpace ι ≃ₗᵢ[ℂ] FockSpace κ) (T : FockOperator ι) :
    (IsFockTraceClass (fockUnitaryChannel U T) ↔ IsFockTraceClass T) ∧
    (IsFockTraceClass T → fockTraceNorm (fockUnitaryChannel U T)=fockTraceNorm T) := by
  have hb := fock_trace_class_basis_independent (unitaryPullbackBasis U) T
  simpa only [IsFockTraceClass,fockTraceNorm,fock_unitary_absolute_value,unitary_diagonal] using hb

/-- The same trace-norm distances are preserved whenever their differences
are in the actual trace-class domain. -/
theorem fock_unitary_trace_distance {ι κ : Type*}
    (U : FockSpace ι ≃ₗᵢ[ℂ] FockSpace κ) (S T : FockOperator ι)
    (hST : IsFockTraceClass (S-T)) :
    IsFockTraceClass (fockUnitaryChannel U S-fockUnitaryChannel U T) ∧
    fockTraceNorm (fockUnitaryChannel U S-fockUnitaryChannel U T)=fockTraceNorm (S-T) := by
  rw [← map_sub]
  exact ⟨(fock_unitary_trace_class U (S-T)).1.mpr hST,(fock_unitary_trace_class U (S-T)).2 hST⟩

/-- Actual trace preservation for every positive trace-class input. -/
theorem fock_unitary_positive_trace {ι κ : Type*}
    (U : FockSpace ι ≃ₗᵢ[ℂ] FockSpace κ) (T : FockOperator ι)
    (hT : 0≤T) (ht : IsFockTraceClass T) :
    fockTrace (fockUnitaryChannel U T)=fockTrace T := by
  rw [positive_trace_eq_norm _ (map_nonneg (fockUnitaryChannel U) hT)
    ((fock_unitary_trace_class U T).1.mpr ht),
    (fock_unitary_trace_class U T).2 ht,positive_trace_eq_norm T hT ht]

/-- No Gaussian restriction is placed on the input density operator. -/
def fockUnitaryDensity {ι κ : Type*}
    (U : FockSpace ι ≃ₗᵢ[ℂ] FockSpace κ) (rho : FockDensity ι) : FockDensity κ where
  operator := fockUnitaryChannel U rho.operator
  traceClass := (fock_unitary_trace_class U rho.operator).1.mpr rho.traceClass
  positive := map_nonneg (fockUnitaryChannel U) rho.positive
  trace_one := (fock_unitary_positive_trace U rho.operator rho.positive rho.traceClass).trans rho.trace_one

lemma fock_unitary_monotone {ι κ : Type*}
    (U : FockSpace ι ≃ₗᵢ[ℂ] FockSpace κ) : Monotone (fockUnitaryChannel U) := by
  intro A B h
  have hp := map_nonneg (fockUnitaryChannel U) (sub_nonneg.mpr h)
  simpa only [map_sub,sub_nonneg] using hp

/-- Supremum preservation is proved for all operator sets, hence in
particular for the bounded increasing nets used in normality. -/
theorem fock_unitary_preserves_suprema {ι κ : Type*}
    (U : FockSpace ι ≃ₗᵢ[ℂ] FockSpace κ) (s : Set (FockOperator ι)) (A : FockOperator ι)
    (hA : IsLUB s A) : IsLUB (fockUnitaryChannel U '' s) (fockUnitaryChannel U A) := by
  constructor
  · rintro _ ⟨B,hB,rfl⟩
    exact fock_unitary_monotone U (hA.1 hB)
  · intro C hC
    have hback : A≤(fockUnitaryChannel U).symm C := by
      apply hA.2
      intro B hB
      have hc := hC ⟨B,hB,rfl⟩
      have hh := fock_unitary_monotone U.symm hc
      change (fockUnitaryChannel U).symm ((fockUnitaryChannel U) B)≤(fockUnitaryChannel U).symm C at hh
      rwa [(fockUnitaryChannel U).symm_apply_apply] at hh
    simpa using fock_unitary_monotone U hback

/-- Rank-one vectors and their actual density operators transform consistently. -/
theorem fock_unitary_rank_one {ι κ : Type*}
    (U : FockSpace ι ≃ₗᵢ[ℂ] FockSpace κ) (x y : FockSpace ι) :
    fockUnitaryChannel U (rankOne ℂ x y)=rankOne ℂ (U x) (U y) := by
  apply operator_ext_ket
  intro j
  change U ((inner ℂ y (U.symm (ket j))) • x)=
    (inner ℂ (U y) (ket j)) • U x
  rw [map_smul]
  congr 1
  simpa using (U.inner_map_map y (U.symm (ket j))).symm

end Inflation.Bosonic

import Inflation.Bosonic.Separability
import Inflation.Bosonic.PureLossLimits

/-! Bounded finite-ket witnesses prove separable => positive EXISTING PT on
the full trace-norm closure. No map PT : S1 -> S1 and no PT convergence of
separable approximants is assumed. The resulting theorem detects the actual
noisy pure-loss output, not only a covariance-matrix surrogate. -/
set_option maxHeartbeats 800000
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

/-- A net of literal finite-support Hilbert vectors. -/
def finiteKet {ι : Type*} (s : Finset ι) (v : FockSpace ι) : FockSpace ι :=
  ∑ i ∈ s, v i • ket i

lemma finite_ket_tendsto {ι : Type*} (v : FockSpace ι) :
    Tendsto (fun s : Finset ι => finiteKet s v) atTop (𝓝 v) := (fockBasis ι).hasSum_repr v

lemma finite_ket_quadratic {ι : Type*} (S : FockOperator ι) (s : Finset ι) (v : FockSpace ι) :
    inner ℂ (finiteKet s v) (S (finiteKet s v))=
      ∑ a ∈ s, ∑ b ∈ s, (star (v a)*v b)*inner ℂ (ket a) (S (ket b)) := by
  simp only [finiteKet,map_sum,map_smul,sum_inner,inner_sum,inner_smul_left,inner_smul_right,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  change v b * (star (v a) * inner ℂ (ket a) (S (ket b))) =
    (star (v a)*v b)*inner ℂ (ket a) (S (ket b))
  ring

/-- PT of the finite rank-one test, hence a genuine bounded finite-rank
observable even when PT is unbounded on the full trace-class space. -/
def finitePTWitness {ι κ : Type*} (s : Finset (ι × κ)) (v : FockSpace (ι × κ)) :
    FockOperator (ι × κ) :=
  ∑ a ∈ s, ∑ b ∈ s, (star (v a)*v b) • matrixUnit (b.1,a.2) (a.1,b.2)

namespace FockTraceClass

lemma bounded_pairing_add_left {ι : Type*} (A B : FockOperator ι) (T : FockTraceClass ι) :
    boundedPairing (A+B) T=boundedPairing A T+boundedPairing B T := by
  simp only [bounded_pairing_apply,add_mul]
  exact fock_trace_add _ _ (fock_trace_class_left_ideal A T.val T.property).1
    (fock_trace_class_left_ideal B T.val T.property).1

lemma bounded_pairing_smul_left {ι : Type*} (z : ℂ) (A : FockOperator ι) (T : FockTraceClass ι) :
    boundedPairing (z • A) T=z*boundedPairing A T := by
  simp only [bounded_pairing_apply,smul_mul_assoc]
  exact fock_trace_smul z _ (fock_trace_class_left_ideal A T.val T.property).1

lemma bounded_pairing_sum_left {ι α : Type*} (s : Finset α) (A : α → FockOperator ι)
    (T : FockTraceClass ι) : boundedPairing (∑ i ∈ s,A i) T=∑ i ∈ s,boundedPairing (A i) T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bounded_pairing_apply,fockTrace]
  | @insert a s ha ih => simp only [Finset.sum_insert ha,bounded_pairing_add_left,ih]

lemma matrix_unit_pairing {ι : Type*} (i j : ι) (T : FockTraceClass ι) :
    boundedPairing (matrixUnit j i) T=inner ℂ (ket i) (T.val (ket j)) := by
  rw [bounded_pairing_apply]
  change fockTrace ((rankOne ℂ (ket j) (ket i)).comp T.val)=_
  rw [rankOne_comp,fock_rank_one_trace,ContinuousLinearMap.adjoint_inner_left]

/-- Literal finite matrix coefficients identify the witness pairing. -/
theorem finite_pt_witness_pairing {ι κ : Type*} {T : FockTraceClass (ι × κ)}
    {S : FockOperator (ι × κ)} (hPT : HasReferencePartialTranspose T.val S)
    (s : Finset (ι × κ)) (v : FockSpace (ι × κ)) :
    boundedPairing (finitePTWitness s v) T=inner ℂ (finiteKet s v) (S (finiteKet s v)) := by
  simp only [finitePTWitness,bounded_pairing_sum_left,bounded_pairing_smul_left,matrix_unit_pairing,
    finite_ket_quadratic]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [hPT a.1 b.1 a.2 b.2]

lemma finite_pt_witness_product_nonneg {ι κ : Type*} (s : Finset (ι × κ))
    (v : FockSpace (ι × κ)) (T : FockTraceClass (ι × κ))
    (hT : T ∈ productPureStates ι κ) : 0≤(boundedPairing (finitePTWitness s v) T).re := by
  obtain ⟨x,y,hx,hy,rfl⟩ := hT
  rw [finite_pt_witness_pairing (product_rank_one_partial_transpose x y)]
  exact ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (rank_one_nonneg _)).re_inner_nonneg_right _

/-- This is the infinite-dimensional closed-separability/PPT theorem. Only
existence of a BOUNDED operator satisfying PT coefficients is assumed. Its
trace-class membership is not needed for this positivity implication. -/
theorem separable_partial_transpose_nonneg {ι κ : Type*} {T : FockTraceClass (ι × κ)}
    {S : FockOperator (ι × κ)} (hT : IsSeparable T)
    (hPT : HasReferencePartialTranspose T.val S) : 0≤S := by
  have hself := reference_pt_selfadjoint hPT (separable_isDensity hT).1.isSelfAdjoint
  apply (ContinuousLinearMap.nonneg_iff_isPositive _).mpr
  apply ContinuousLinearMap.isPositive_def'.mpr
  refine ⟨hself,?_⟩
  intro v
  have hf : ∀ s : Finset (ι × κ),0≤(inner ℂ (finiteKet s v) (S (finiteKet s v))).re := by
    intro s
    rw [← finite_pt_witness_pairing hPT]
    exact separable_bounded_witness_nonneg _ (finite_pt_witness_product_nonneg s v) hT
  have hv := finite_ket_tendsto v
  have hl : Tendsto (fun s : Finset (ι × κ)=>(inner ℂ (finiteKet s v) (S (finiteKet s v))).re)
      atTop (𝓝 (inner ℂ v (S v)).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (hv.inner (S.continuous.tendsto v |>.comp hv))
  have hn : 0≤(inner ℂ v (S v)).re := ge_of_tendsto hl (Filter.Eventually.of_forall hf)
  change 0≤(inner ℂ (S v) v).re
  rw [show (inner ℂ (S v) v).re=(inner ℂ v (S v)).re from inner_re_symm (𝕜:=ℂ) (S v) v]
  exact hn

/-- A domain-safe consequence for the ACTUAL logarithmic trace norm. -/
theorem separable_partial_transpose_log_zero {ι κ : Type*} {T S : FockTraceClass (ι × κ)}
    (hT : IsSeparable T) (hPT : HasReferencePartialTranspose T.val S.val) : Real.log ‖S‖=0 := by
  have hd := separable_isDensity hT
  have hs := reference_pt_selfadjoint hPT hd.1.isSelfAdjoint
  have ht : fockTrace S.val=1 := (reference_pt_trace hPT).trans hd.2
  exact (selfadjoint_trace_one_log_norm S.val hs S.property ht).2.1.mpr
    (separable_partial_transpose_nonneg hT hPT)

/-- The fixed manuscript TMSV input produces a genuinely entangled noisy
output for every positive transmission, including the interval (0,1). -/
theorem source_tmsv_loss_not_separable (n eta : ℝ) (hn : 0<n) (he0 : 0<eta) (he1 : eta≤1) :
    ¬ IsSeparable (ofDensity (pureLossDensity eta he0.le he1 (sourceTMSV n hn))) := by
  obtain ⟨S,hPT,hself,htrace,hnegative,hlog⟩ := source_tmsv_loss_npt n eta hn he0 he1
  intro hsep
  exact hnegative (separable_partial_transpose_nonneg hsep hPT)

end FockTraceClass
end Inflation.Bosonic

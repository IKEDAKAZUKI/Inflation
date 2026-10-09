import Inflation.Bosonic.ProductStates
import Inflation.Bosonic.SeparablePPT
import Inflation.Bosonic.PureLossMixedOutput

/-! Pure loss is entanglement breaking exactly at zero transmission, for
ALL actual joint density inputs and arbitrary reference index types. Reset
separability is proved for the actual reference marginal, not just for TMSV. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal
namespace FockTraceClass

/-- Actual compression onto the system vacuum. -/
def vacuumCompression {κ : Type*} : FockTraceClass (ℕ × κ) →L[ℂ] FockTraceClass κ :=
  sandwich (fockLeftEmbed (ket (0:ℕ))).adjoint (fockLeftEmbed (ket (0:ℕ)))

lemma vacuum_compression_coefficient {κ : Type*} (T : FockTraceClass (ℕ × κ)) (r s : κ) :
    inner ℂ (ket r) ((vacuumCompression T).val (ket s))=
      inner ℂ (ket (0,r)) (T.val (ket (0,s))) := by
  change inner ℂ (ket r) ((fockLeftEmbed (ket (0:ℕ))).adjoint
    (T.val (fockLeftEmbed (ket (0:ℕ)) (ket s))))=_
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [fock_left_embed_apply,fock_product_kets]

lemma vacuum_compression_nonneg {κ : Type*} (T : FockTraceClass (ℕ × κ)) (hT : 0≤T.val) :
    0≤(vacuumCompression T).val := by
  simpa only [vacuumCompression,ContinuousLinearMap.adjoint_adjoint] using
    sandwich_nonneg (fockLeftEmbed (ket (0:ℕ))).adjoint T hT

/-- An operator identity for every trace-class input, including nonpositive
ones: the reset output is vacuum tensor its actual reference marginal. -/
theorem pure_loss_zero_factorization {κ : Type*} (T : FockTraceClass (ℕ × κ)) :
    leftProduct (ket (0:ℕ)) (vacuumCompression (pureLoss 0 (by norm_num) (by norm_num) T))=
      pureLoss 0 (by norm_num) (by norm_num) T := by
  apply FockTraceClass.ext
  apply operator_ext_ket
  rintro ⟨b,s⟩
  apply lp.ext
  funext p
  rcases p with ⟨a,r⟩
  have hcoef : inner ℂ (ket (a,r)) ((leftProduct (ket (0:ℕ))
    (vacuumCompression (pureLoss 0 (by norm_num) (by norm_num) T))).val (ket (b,s)))=
    inner ℂ (ket (a,r)) ((pureLoss 0 (by norm_num) (by norm_num) T).val (ket (b,s))) := by
    rw [left_product_coefficient,vacuum_compression_coefficient,
      pure_loss_zero_coefficient,pure_loss_zero_coefficient]
    by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp [ha,hb,ket_apply,eq_comm]
  simpa only [ket_inner] using hcoef

/-- Full-reference reset separability. The input is arbitrary; the proof
never assumes Gaussianity, purity, finite rank, finite support, or a PT limit. -/
theorem pure_loss_zero_separable {κ : Type*} (T : FockTraceClass (ℕ × κ)) (hT : IsDensity T) :
    IsSeparable (pureLoss 0 (by norm_num) (by norm_num) T) := by
  let U := pureLoss 0 (by norm_num) (by norm_num) T
  let R := vacuumCompression U
  have hU : IsDensity U := ⟨pure_loss_nonneg 0 (by norm_num) (by norm_num) T hT.1,
    (pure_loss_trace 0 (by norm_num) (by norm_num) T).trans hT.2⟩
  have he : leftProduct (ket (0:ℕ)) R=U := pure_loss_zero_factorization T
  have hR : IsDensity R := by
    refine ⟨vacuum_compression_nonneg U hU.1,?_⟩
    rw [← left_product_trace (ket (0:ℕ)) (ket_norm 0) R,he]
    exact hU.2
  change IsSeparable U
  rw [← he]
  exact left_product_density_separable (ket (0:ℕ)) (ket_norm 0) R hR

/-- The usual all-input, all-reference operator definition for this
constructed channel family; it is not the scalar Gaussian EB threshold. -/
def PureLossAllReferenceEB (eta : ℝ) (he0 : 0≤eta) (he1 : eta≤1) : Prop :=
  ∀ (κ : Type) (T : FockTraceClass (ℕ × κ)), IsDensity T → IsSeparable (pureLoss eta he0 he1 T)

/-- Actual pure-loss entanglement breaking, including both endpoints. -/
theorem pure_loss_all_reference_eb_iff (eta : ℝ) (he0 : 0≤eta) (he1 : eta≤1) :
    PureLossAllReferenceEB eta he0 he1 ↔ eta=0 := by
  constructor
  · intro h
    by_contra hne
    have hp : 0<eta := lt_of_le_of_ne he0 (Ne.symm hne)
    let rho := sourceTMSV 1 (by norm_num)
    have hd : IsDensity (ofDensity rho) := ⟨rho.positive,rho.trace_one⟩
    exact source_tmsv_loss_not_separable 1 eta (by norm_num) hp he1 (h ℕ (ofDensity rho) hd)
  · rintro rfl
    intro κ T hT
    exact pure_loss_zero_separable T hT


/-- The same actual TMSV logarithmic negativity detects ALL-reference EB
for the constructed loss family. This is not the general Gaussian theorem. -/
theorem tmsv_loss_log_zero_iff_all_reference_eb {eta lam : ℝ}
    (he0 : 0≤eta) (he1 : eta≤1) (h0 : 0<lam) (h1 : lam<1) :
    Real.log ‖tmsvLossOutputPT eta he0 he1 lam h0.le h1‖=0 ↔ PureLossAllReferenceEB eta he0 he1 :=
  (tmsv_loss_log_zero_iff he0 he1 h0 h1).trans (pure_loss_all_reference_eb_iff eta he0 he1).symm

/-- Preserve the source's finite-energy parameter n and the identical input
state; the output/PT domain is established before applying the EB zero test. -/
theorem source_loss_zero_eb (n eta : ℝ) (hn : 0<n) (he0 : 0≤eta) (he1 : eta≤1) :
    ∃ S : FockTraceClass (ℕ × ℕ),
      HasReferencePartialTranspose (pureLossDensity eta he0 he1 (sourceTMSV n hn)).operator S.val ∧
      IsSelfAdjoint S.val ∧ trace S=1 ∧
      (Real.log ‖S‖=0 ↔ PureLossAllReferenceEB eta he0 he1) := by
  obtain ⟨h0,h1⟩ := tmsv_parameter_range hn
  let S := tmsvLossOutputPT eta he0 he1 (tmsvParameter n) h0.le h1
  have hd := tmsv_loss_output_domain he0 he1 h0.le h1
  exact ⟨S,hd.2.2.1,hd.2.2.2.1,hd.2.2.2.2,
    tmsv_loss_log_zero_iff_all_reference_eb he0 he1 h0 h1⟩

/-- Equality of first-zero and EB threshold sets precedes taking infima.
This is only for an arbitrary time-parameterized pure-loss family. -/
theorem pure_loss_zero_eb_threshold_sets (eta : ℝ → ℝ)
    (he0 : ∀ t,0≤eta t) (he1 : ∀ t,eta t≤1) (a lam : ℝ) (h0 : 0<lam) (h1 : lam<1) :
    {t : ℝ | a≤t ∧ Real.log ‖tmsvLossOutputPT (eta t) (he0 t) (he1 t) lam h0.le h1‖=0}=
      {t : ℝ | a≤t ∧ PureLossAllReferenceEB (eta t) (he0 t) (he1 t)} := by
  ext t
  exact and_congr_right (fun _=>tmsv_loss_log_zero_iff_all_reference_eb (he0 t) (he1 t) h0 h1)

theorem pure_loss_zero_eb_first_time (eta : ℝ → ℝ)
    (he0 : ∀ t,0≤eta t) (he1 : ∀ t,eta t≤1) (a lam : ℝ) (h0 : 0<lam) (h1 : lam<1) :
    sInf {t : ℝ | a≤t ∧ Real.log ‖tmsvLossOutputPT (eta t) (he0 t) (he1 t) lam h0.le h1‖=0}=
      sInf {t : ℝ | a≤t ∧ PureLossAllReferenceEB (eta t) (he0 t) (he1 t)} :=
  congrArg sInf (pure_loss_zero_eb_threshold_sets eta he0 he1 a lam h0 h1)

end FockTraceClass
end Inflation.Bosonic

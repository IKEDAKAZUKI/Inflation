import Inflation.Bosonic.FockPhases
import Inflation.Bosonic.TMSVQuadratures

/-! Actual local number-phase output/PT and source covariance bridge. -/

noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal CStarAlgebra NonUnitalContinuousFunctionalCalculus

/-- An actual system-only unitary, acting on an arbitrary reference type,
intertwines the canonical unbounded ladder graphs on their actual domains. -/
theorem number_phase_ladder_domains (z : ℂ) (hz : ‖z‖=1)
    (psi a c : FockSpace (ℕ × ℕ)) (side : Fin 2)
    (ha : HasAnnihilationImage side psi a) (hc : HasCreationImage side psi c) :
    HasAnnihilationImage side (numberPhaseUnitary z hz psi)
      ((if side=0 then z else 1) • numberPhaseUnitary z hz a) ∧
    HasCreationImage side (numberPhaseUnitary z hz psi)
      ((if side=0 then star z else 1) • numberPhaseUnitary z hz c) := by
  have hU : ∀ x : FockSpace (ℕ × ℕ),∀ p : ℕ × ℕ,numberPhaseUnitary z hz x p=z^p.1*x p := fun _ _=>rfl
  constructor
  · rintro ⟨i,j⟩
    change (if side=0 then z else 1)*(numberPhaseUnitary z hz a (i,j))=_
    rw [hU,ha (i,j)]
    fin_cases side <;> simp [annihilationCoefficient,hU,pow_succ] <;> ring
  · rintro ⟨i,j⟩
    change (if side=0 then star z else 1)*(numberPhaseUnitary z hz c (i,j))=_
    rw [hU,hc (i,j)]
    fin_cases side
    · cases i with
      | zero => simp [creationCoefficient]
      | succ i =>
        simp only [creationCoefficient,hU,Nat.succ_eq_add_one,pow_succ]
        simp only [Fin.zero_eta,Fin.isValue,Fin.reduceFinMk,ite_true]
        have hu := unit_modulus_star_mul hz
        calc
          _ = (star z*z)*(z^i*((Real.sqrt (i+1):ℂ)*psi (i,j))) := by ring
          _ = _ := by rw [hu,one_mul];ring
    · cases j with
      | zero => simp [creationCoefficient]
      | succ j => simp [creationCoefficient,hU];ring

/-- This is the genuine density-operator output of the constructed local
normal CP unitary channel, not an assigned covariance matrix. -/
def tmsvPhaseOutput (n : ℝ) (hn : 0<n) (z : ℂ) (hz : ‖z‖=1) : FockDensity (ℕ × ℕ) :=
  fockUnitaryDensity (numberPhaseUnitary z hz) (sourceTMSV n hn)

def tmsvPhaseOutputPT (n : ℝ) (z : ℂ) (hz : ‖z‖=1) : FockOperator (ℕ × ℕ) :=
  fockUnitaryChannel (numberPhaseUnitary z hz) (schmidtPartialTranspose (tmsvCoefficient (tmsvParameter n)))

/-- Actual output PT and negativity for every number-phase channel. The
arbitrary noisy Gaussian/MS/QSI output theorem remains a separate obligation. -/
theorem tmsv_phase_output_PT (n : ℝ) (hn : 0<n) (z : ℂ) (hz : ‖z‖=1) :
    HasReferencePartialTranspose (tmsvPhaseOutput n hn z hz).operator (tmsvPhaseOutputPT n z hz) ∧
    IsSelfAdjoint (tmsvPhaseOutputPT n z hz) ∧ IsFockTraceClass (tmsvPhaseOutputPT n z hz) ∧
    fockTrace (tmsvPhaseOutputPT n z hz)=1 ∧ ¬0≤tmsvPhaseOutputPT n z hz ∧
    fockTraceNorm (tmsvPhaseOutputPT n z hz)=(1+tmsvParameter n)/(1-tmsvParameter n) ∧
    0<Real.log (fockTraceNorm (tmsvPhaseOutputPT n z hz)) := by
  obtain ⟨h0,h1⟩ := tmsv_parameter_range hn
  have hp := tmsv_partial_transpose_trace_norm h0.le h1
  have ht := tmsv_PT_selfadjoint_trace h0.le h1
  let U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ) := numberPhaseUnitary z hz
  have hd : IsFockTraceClass (fockUnitaryChannel U (schmidtPartialTranspose (tmsvCoefficient (tmsvParameter n)))) :=
    (fock_unitary_trace_class U _).1.mpr hp.2.2.1
  have he := (fock_unitary_trace_class U _).2 hp.2.2.1
  have hsa : IsSelfAdjoint (tmsvPhaseOutputPT n z hz) := by
    change star (fockUnitaryChannel U _)=fockUnitaryChannel U _
    rw [← map_star,ht.1.star_eq]
  refine ⟨local_phase_partial_transpose _ _ _ _ hp.1,hsa,hd,?_,?_,he.trans hp.2.2.2,?_⟩
  · exact (fock_phase_channel_trace _ _ _).trans ht.2.2
  · intro hpos
    have hb := map_nonneg (fockUnitaryChannel U).symm hpos
    change 0≤(fockUnitaryChannel U).symm (fockUnitaryChannel U _) at hb
    rw [(fockUnitaryChannel U).symm_apply_apply] at hb
    exact tmsv_PT_not_positive h0 h1 hb
  · change 0<Real.log (fockUnitaryChannel U _ |> fockTraceNorm)
    rw [he]
    exact tmsv_input_log_negativity_positive h0 h1

/-- The canonical quadrature images of the actual output vector. -/
def tmsvPhaseQuadratureVector (n : ℝ) (z : ℂ) (hz : ‖z‖=1)
    (i : Fin 2 × Fin 2) : FockSpace (ℕ × ℕ) :=
  let U := numberPhaseUnitary z hz
  let a := (if i.1=0 then z else 1) • U (tmsvAnnihilationVector n i.1)
  let c := (if i.1=0 then star z else 1) • U (tmsvCreationVector n i.1)
  if i.2=0 then ((Real.sqrt 2/2 : ℝ):ℂ) • (a+c)
  else (Complex.I*((Real.sqrt 2/2 : ℝ):ℂ)) • (c-a)

theorem tmsv_phase_quadrature_domains {n : ℝ} (hn : 0<n) (z : ℂ) (hz : ‖z‖=1)
    (i : Fin 2 × Fin 2) :
    HasQuadratureImage i (numberPhaseUnitary z hz (sourceTMSVVector n)) (tmsvPhaseQuadratureVector n z hz i) := by
  have h := tmsv_ladder_images hn i.1
  have hg := number_phase_ladder_domains z hz (sourceTMSVVector n)
    (tmsvAnnihilationVector n i.1) (tmsvCreationVector n i.1) i.1 h.1 h.2
  intro p
  by_cases hq : i.2=0
  · simp only [tmsvPhaseQuadratureVector,quadratureCoefficient,hq,ite_true,
      lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,lp.coeFn_add,Pi.add_apply]
    have ha := hg.1 p
    have hc := hg.2 p
    simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul] at ha hc
    rw [ha,hc]
  · simp only [tmsvPhaseQuadratureVector,quadratureCoefficient,hq,ite_false,
      lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,lp.coeFn_sub,Pi.sub_apply]
    have ha := hg.1 p
    have hc := hg.2 p
    simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul] at ha hc
    rw [ha,hc]

def tmsvPhaseQuadratureWeights (n : ℝ) (z : ℂ) (i : Fin 2 × Fin 2) : ℂ × ℂ :=
  let s : ℂ := ((Real.sqrt 2/2 : ℝ):ℂ)
  let lam : ℂ := tmsvParameter n
  if i.1=0 then
    if i.2=0 then (s*z*lam,s*star z) else (-Complex.I*s*z*lam,Complex.I*s*star z)
  else if i.2=0 then (s,s*lam) else (Complex.I*s,-Complex.I*s*lam)

lemma tmsv_phase_quadrature_linear_combination (n : ℝ) (z : ℂ) (hz : ‖z‖=1)
    (i : Fin 2 × Fin 2) :
    tmsvPhaseQuadratureVector n z hz i=numberPhaseUnitary z hz
      ((tmsvPhaseQuadratureWeights n z i).1 • tmsvLowerVector n+
        (tmsvPhaseQuadratureWeights n z i).2 • tmsvUpperVector n) := by
  rcases i with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp only [tmsvPhaseQuadratureVector,tmsvPhaseQuadratureWeights,tmsvAnnihilationVector,tmsvCreationVector,
      Prod.fst,Prod.snd,Fin.zero_eta,Fin.isValue,Fin.reduceFinMk,ite_true,ite_false,show (1:Fin 2)≠0 by decide,map_smul,map_add] <;> module

theorem tmsv_phase_mean_zero {n : ℝ} (hn : 0<n) (z : ℂ) (hz : ‖z‖=1)
    (i : Fin 2 × Fin 2) :
    inner ℂ (numberPhaseUnitary z hz (sourceTMSVVector n)) (tmsvPhaseQuadratureVector n z hz i)=0 := by
  have ha := tmsv_raising_weight_summable hn
  have hc := (tmsv_coefficient_sum (tmsv_parameter_range hn).1.le (tmsv_parameter_range hn).2).summable
  have hp := tmsv_coefficient_nonneg (tmsv_parameter_range hn).1.le
  have hL : inner ℂ (sourceTMSVVector n) (tmsvLowerVector n)=0 := schmidt_lower_inner_zero _ _ hc hp ha
  have hU : inner ℂ (sourceTMSVVector n) (tmsvUpperVector n)=0 := schmidt_upper_inner_zero _ _ hc hp ha
  rw [tmsv_phase_quadrature_linear_combination,(numberPhaseUnitary z hz).inner_map_map]
  simp only [inner_add_right,inner_smul_right,hL,hU,mul_zero,add_zero]

def tmsvPhaseActualCovariance (n : ℝ) (z : ℂ) (hz : ‖z‖=1) :
    (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℝ :=
  fun i j=>(inner ℂ (tmsvPhaseQuadratureVector n z hz i) (tmsvPhaseQuadratureVector n z hz j)).re

/-- All sixteen entries of the SAME physical output covariance. In the
system block X=[[re z,-im z],[im z,re z]], Y=0, and the cross block is c X Z. -/
theorem tmsv_phase_actual_covariance_entries {n : ℝ} (hn : 0<n) (z : ℂ) (hz : ‖z‖=1)
    (i j : Fin 2 × Fin 2) :
    tmsvPhaseActualCovariance n z hz i j=
      if i.1=j.1 then (if i.2=j.2 then n+1/2 else 0)
      else Real.sqrt (n*(n+1))*
        (if i.2=j.2 then (if i.2=0 then z.re else -z.re) else z.im) := by
  have hs : Real.sqrt 2^2=2 := Real.sq_sqrt (by norm_num)
  have hl : tmsvParameter n^2*(n+1)=n := by
    rw [show tmsvParameter n^2=n/(n+1) from Real.sq_sqrt (by positivity)]
    field_simp
  have hc := tmsv_parameter_cross hn
  have hz2 : z.re^2+z.im^2=1 := by
    have hh := Complex.sq_norm z
    simpa [Complex.normSq_apply,hz,pow_two] using hh.symm
  have hre : z.re^2=1-z.im^2 := by linarith
  ring_nf at hl hc
  unfold tmsvPhaseActualCovariance
  rw [tmsv_phase_quadrature_linear_combination,tmsv_phase_quadrature_linear_combination,
    (numberPhaseUnitary z hz).inner_map_map,tmsv_two_vector_gram hn]
  rcases i with ⟨i,a⟩
  rcases j with ⟨j,b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp [tmsvPhaseQuadratureWeights,Complex.star_def,Complex.mul_re,Complex.mul_im] <;>
    (try ring_nf) <;> (try rw [hs]) <;> (try rw [hre]) <;> (try ring_nf) <;>
    first | (simp; done) | nlinarith [hl,hc] | linear_combination z.re*hc |
      linear_combination -z.re*hc | linear_combination z.im*hc | linear_combination -z.im*hc

/-- The source density, unitary channel output, unbounded quadrature domains
and covariance refer to the same actual state. -/
theorem tmsv_phase_actual_output_covariance (n : ℝ) (hn : 0<n) (z : ℂ) (hz : ‖z‖=1) :
    HasPureFockCovariance (tmsvPhaseOutput n hn z hz).operator (tmsvPhaseActualCovariance n z hz) := by
  refine ⟨numberPhaseUnitary z hz (sourceTMSVVector n),tmsvPhaseQuadratureVector n z hz,?_,?_,
    tmsv_phase_quadrature_domains hn z hz,tmsv_phase_mean_zero hn z hz,fun _ _=>rfl⟩
  · exact fock_unitary_rank_one _ _ _
  · rw [(numberPhaseUnitary z hz).norm_map]
    exact (tmsv_state_normalized (tmsv_parameter_range hn).1.le (tmsv_parameter_range hn).2).1

end Inflation.Bosonic

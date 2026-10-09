import Inflation.Bosonic.FockTrace

/-! Concrete operator states, unnormalized TMSV truncations and the
finite-rank obstruction to an everywhere trace-norm-bounded partial transpose.
No normal Gaussian channel or tensor-extension existence is an input here. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal CStarAlgebra NonUnitalContinuousFunctionalCalculus

/-- Actual positive trace-one operator; every inhabitant supplies the proved
canonical-basis absolute-value summability condition. -/
structure FockDensity (ι : Type*) where
  operator : FockOperator ι
  traceClass : IsFockTraceClass operator
  positive : 0 ≤ operator
  trace_one : fockTrace operator = 1

noncomputable def sourceTMSV (n : ℝ) (hn : 0<n) : FockDensity (ℕ × ℕ) where
  operator := schmidtDensity (tmsvCoefficient (tmsvParameter n))
  traceClass := (tmsv_partial_transpose_trace_norm (tmsv_parameter_range hn).1.le
    (tmsv_parameter_range hn).2).2.1
  positive := (tmsv_state_normalized (tmsv_parameter_range hn).1.le (tmsv_parameter_range hn).2).2.1
  trace_one := (tmsv_state_normalized (tmsv_parameter_range hn).1.le (tmsv_parameter_range hn).2).2.2.1

lemma schmidt_truncation_vector (c : ℕ → ℝ) (K : ℕ) :
    schmidtVector (truncateSchmidt c K) = ∑ i∈Finset.range K,(c i : ℂ) • ket (i,i) := by
  unfold schmidtVector
  rw [tsum_eq_sum (s:=Finset.range K)]
  · apply Finset.sum_congr rfl
    intro i hi
    simp [truncateSchmidt,Finset.mem_range.mp hi]
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp [truncateSchmidt,hi]

lemma tmsv_truncation_trace {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam<1) (K : ℕ) :
    fockTrace (schmidtDensity (truncateSchmidt (tmsvCoefficient lam) K)) =
      ((1-lam^(2*K) : ℝ):ℂ) := by
  rw [schmidtDensity,rank_one_trace,schmidt_vector_norm_square _
    (truncate_schmidt_summable _ _) (truncate_schmidt_nonneg _ (tmsv_coefficient_nonneg h0) K)]
  have he : (fun i=>truncateSchmidt (tmsvCoefficient lam) K i^2) =
      truncateSchmidt (fun i=>tmsvCoefficient lam i^2) K := by
    funext i
    unfold truncateSchmidt
    split_ifs <;> simp
  rw [he,truncate_schmidt_sum,tmsv_square_prefix h0 h1,pow_mul]

/-- Trace-class input and reference partial transpose with the actual source
energy parameter, exact trace norm, and the unnormalized geometric cutoff. -/
theorem source_tmsv_operator_bridge (n : ℝ) (hn : 0<n) :
    let lam := tmsvParameter n
    let rho := (sourceTMSV n hn).operator
    let pt := schmidtPartialTranspose (tmsvCoefficient lam)
    HasReferencePartialTranspose rho pt ∧ IsFockTraceClass pt ∧
      fockTraceNorm rho = 1 ∧ fockTraceNorm pt = (1+lam)/(1-lam) ∧
      0 < Real.log (fockTraceNorm pt) ∧
      (∀ K : ℕ,
        fockTrace (schmidtDensity (truncateSchmidt (tmsvCoefficient lam) K)) =
          ((1-lam^(2*K):ℝ):ℂ) ∧
        IsFockTraceClass (pt-schmidtPartialTranspose (truncateSchmidt (tmsvCoefficient lam) K)) ∧
        fockTraceNorm (pt-schmidtPartialTranspose (truncateSchmidt (tmsvCoefficient lam) K)) =
          ((1+lam)/(1-lam))*(2*lam^K-lam^(2*K)) ∧
        fockTraceNorm (pt-schmidtPartialTranspose (truncateSchmidt (tmsvCoefficient lam) K)) ≤
          2*((1+lam)/(1-lam))*lam^K) := by
  obtain ⟨h0,h1⟩ := tmsv_parameter_range hn
  have hs := tmsv_state_normalized h0.le h1
  have hp := tmsv_partial_transpose_trace_norm h0.le h1
  refine ⟨hp.1,hp.2.2.1,hs.2.2.2,hp.2.2.2,tmsv_input_log_negativity_positive h0 h1,?_⟩
  intro K
  exact ⟨tmsv_truncation_trace h0.le h1 K,tmsv_partial_transpose_truncation_exact h0.le h1 K⟩

noncomputable def maximallyEntangledCoefficient (d : ℕ) : ℕ → ℝ :=
  truncateSchmidt (fun _=> (Real.sqrt (d:ℝ))⁻¹) d

lemma maximally_entangled_coefficient_nonneg (d i : ℕ) :
    0 ≤ maximallyEntangledCoefficient d i :=
  truncate_schmidt_nonneg _ (fun _=>inv_nonneg.mpr (Real.sqrt_nonneg _)) d i

lemma maximally_entangled_coefficient_sum (d : ℕ) :
    (∑' i,maximallyEntangledCoefficient d i) = (d:ℝ)*(Real.sqrt (d:ℝ))⁻¹ := by
  rw [maximallyEntangledCoefficient,truncate_schmidt_sum]
  simp

lemma maximally_entangled_square_sum {d : ℕ} (hd : 0<d) :
    (∑' i,maximallyEntangledCoefficient d i^2) = 1 := by
  have he : (fun i=>maximallyEntangledCoefficient d i^2) =
      truncateSchmidt (fun _=>(Real.sqrt (d:ℝ))⁻¹^2) d := by
    funext i
    unfold maximallyEntangledCoefficient truncateSchmidt
    split_ifs <;> simp
  rw [he,truncate_schmidt_sum]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hd0 : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [inv_pow,Real.sq_sqrt (by positivity),mul_inv_cancel₀ hd0]

/-- Finite-dimensional entangled states embedded in TWO infinite Fock
spaces. Their input trace norm is one and PT trace norm is the dimension. -/
theorem maximally_entangled_trace_norms {d : ℕ} (hd : 0<d) :
    let c := maximallyEntangledCoefficient d
    let rho := schmidtDensity c
    let pt := schmidtPartialTranspose c
    0 ≤ rho ∧ IsFockTraceClass rho ∧ fockTrace rho = 1 ∧
      fockTraceNorm rho = 1 ∧ HasReferencePartialTranspose rho pt ∧
      IsFockTraceClass pt ∧ fockTraceNorm pt = (d:ℝ) := by
  let c := maximallyEntangledCoefficient d
  have hc : Summable c := truncate_schmidt_summable _ _
  have hcn := maximally_entangled_coefficient_nonneg d
  have hn : ‖schmidtVector c‖^2=1 :=
    (schmidt_vector_norm_square c hc hcn).trans (maximally_entangled_square_sum hd)
  have hp := schmidt_partial_transpose_trace_class c hc hcn
  refine ⟨rank_one_nonneg _,rank_one_trace_class _,?_,?_,
    schmidt_partial_transpose_correct c hc hcn,hp.1,?_⟩
  · change fockTrace (rankOne ℂ _ _) = _
    rw [rank_one_trace,hn]
    norm_num
  · change fockTraceNorm (rankOne ℂ _ _) = _
    rw [rank_one_trace_norm,hn]
  · rw [hp.2,maximally_entangled_coefficient_sum,mul_pow,inv_pow,Real.sq_sqrt (by positivity)]
    have hdn : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp

/-- No dimension-independent trace-norm bound is available even on actual
positive trace-one finite-rank states inside the two-boson Fock space. Thus
an everywhere bounded partial-transpose extension cannot be assumed. -/
theorem no_uniform_partial_transpose_trace_bound :
    ¬ ∃ C : ℝ, ∀ rho pt : FockOperator (ℕ × ℕ),
      0 ≤ rho → IsFockTraceClass rho → fockTrace rho=1 →
      HasReferencePartialTranspose rho pt → IsFockTraceClass pt →
      fockTraceNorm pt ≤ C*fockTraceNorm rho := by
  rintro ⟨C,hC⟩
  obtain ⟨d,hd⟩ := exists_nat_gt (max C 0)
  have hd0 : 0<d := by exact_mod_cast ((le_max_right C 0).trans_lt hd)
  obtain ⟨hp,hTC,htr,hn,hPT,hPTC,hpn⟩ := maximally_entangled_trace_norms hd0
  have hh := hC _ _ hp hTC htr hPT hPTC
  rw [hn,hpn,mul_one] at hh
  exact (not_le.mpr ((le_max_left C 0).trans_lt hd)) hh

end Inflation.Bosonic

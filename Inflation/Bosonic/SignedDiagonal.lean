import Inflation.Bosonic.FockTrace

/-! Signed summable spectra on the ACTUAL infinite Fock space.
The absolute-value formula is proved with CFC; negative weights are never
reinterpreted as positive density operators. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal CStarAlgebra NonUnitalContinuousFunctionalCalculus

/-- Absolutely summable real coefficients need not be nonnegative. -/
theorem signed_matrix_unit_series_summable {ι κ : Type*} (a : κ → ℝ)
    (ha : Summable a) (f g : κ → ι) :
    Summable (fun k => (a k : ℂ) • matrixUnit (f k) (g k)) := by
  apply Summable.of_norm
  simpa only [norm_smul,matrix_unit_norm,mul_one,Complex.norm_real] using ha.norm

/-- Evaluation of the existing diagonal operator for a signed spectrum. -/
theorem signed_diagonal_ket {ι : Type*} [DecidableEq ι]
    (a : ι → ℝ) (ha : Summable a) (j : ι) :
    diagonalOperator a (ket j)=(a j : ℂ) • ket j := by
  have hs := signed_matrix_unit_series_summable a ha id id
  have he := (ContinuousLinearMap.apply ℂ (FockSpace ι) (ket j)).map_tsum hs
  change ((ContinuousLinearMap.apply ℂ (FockSpace ι) (ket j))
    (∑' k,(a k : ℂ) • matrixUnit (id k) (id k)))=_
  rw [he]
  simp only [ContinuousLinearMap.apply_apply,ContinuousLinearMap.smul_apply,
    matrix_unit_ket,smul_ite,smul_zero]
  exact tsum_ite_eq j _

lemma signed_diagonal_adjoint_ket {ι : Type*} [DecidableEq ι]
    (a : ι → ℝ) (ha : Summable a) (j : ι) :
    star (diagonalOperator a) (ket j)=(a j : ℂ) • ket j := by
  apply lp.ext
  funext k
  rw [← ket_inner k,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,signed_diagonal_ket a ha]
  simp only [inner_smul_left,ket_inner,ket_apply,lp.coeFn_smul,Pi.smul_apply,
    smul_eq_mul,Complex.star_def,Complex.conj_ofReal]
  by_cases h : k=j
  · simp [h]
  · simp [h,Ne.symm h]

theorem signed_diagonal_selfadjoint {ι : Type*} [DecidableEq ι]
    (a : ι → ℝ) (ha : Summable a) : IsSelfAdjoint (diagonalOperator a) := by
  apply operator_ext_ket
  intro j
  rw [signed_diagonal_adjoint_ket a ha,signed_diagonal_ket a ha]

/-- The signed spectrum has the expected ACTUAL positive absolute value. -/
theorem signed_diagonal_abs {ι : Type*} [DecidableEq ι]
    (a : ι → ℝ) (ha : Summable a) :
    CFC.abs (diagonalOperator a)=diagonalOperator (fun i=>|a i|) := by
  have habs : Summable (fun i=>|a i|) := by simpa only [Real.norm_eq_abs] using ha.norm
  rw [CFC.abs,CFC.sqrt_eq_iff _ _ (star_mul_self_nonneg _)
    (diagonal_operator_nonneg _ habs (fun i=>abs_nonneg (a i)))]
  apply operator_ext_ket
  intro j
  simp only [ContinuousLinearMap.mul_apply,signed_diagonal_ket a ha,
    diagonal_operator_ket _ habs (fun i=>abs_nonneg (a i)),map_smul,
    signed_diagonal_adjoint_ket a ha,smul_smul]
  congr 1
  norm_cast
  exact abs_mul_abs_self (a j)

theorem signed_diagonal_trace_class_norm {ι : Type*} [DecidableEq ι]
    (a : ι → ℝ) (ha : Summable a) :
    IsFockTraceClass (diagonalOperator a) ∧
    fockTraceNorm (diagonalOperator a)=∑' i,|a i| := by
  have habs : Summable (fun i=>|a i|) := by simpa only [Real.norm_eq_abs] using ha.norm
  have he : ∀ i,(inner ℂ (ket i) (CFC.abs (diagonalOperator a) (ket i))).re=|a i| := by
    intro i
    rw [signed_diagonal_abs a ha,diagonal_operator_ket _ habs (fun i=>abs_nonneg (a i))]
    simp only [inner_smul_right,ket_inner,ket_apply,ite_true,mul_one,Complex.ofReal_re]
  exact ⟨by simpa only [IsFockTraceClass,he] using habs,by simp only [fockTraceNorm,he]⟩

theorem signed_diagonal_trace {ι : Type*} [DecidableEq ι]
    (a : ι → ℝ) (ha : Summable a) :
    HasSum (fun i=>inner ℂ (ket i) (diagonalOperator a (ket i))) ((∑' i,a i : ℝ):ℂ) ∧
    fockTrace (diagonalOperator a)=((∑' i,a i : ℝ):ℂ) := by
  have he : ∀ i,inner ℂ (ket i) (diagonalOperator a (ket i))=(a i : ℂ) := by
    intro i
    rw [signed_diagonal_ket a ha,inner_smul_right]
    simp
  have hs := Complex.ofRealCLM.hasSum ha.hasSum
  have hs0 : HasSum (fun i=>inner ℂ (ket i) (diagonalOperator a (ket i))) ((∑' i,a i : ℝ):ℂ) := by
    simpa [he] using hs
  exact ⟨hs0,hs0.tsum_eq⟩

/-- Order is checked against the actual operator, including negative entries. -/
theorem signed_diagonal_nonneg_iff {ι : Type*} [DecidableEq ι]
    (a : ι → ℝ) (ha : Summable a) :
    0≤diagonalOperator a ↔ ∀ i,0≤a i := by
  constructor
  · intro hp i
    have hi := ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hp).re_inner_nonneg_right (ket i)
    rw [signed_diagonal_ket a ha,inner_smul_right] at hi
    simpa using hi
  · exact diagonal_operator_nonneg a ha

/-- The trace-norm difference is the l1 distance of signed spectra. -/
theorem signed_diagonal_sub {ι : Type*} [DecidableEq ι]
    (a b : ι → ℝ) (ha : Summable a) (hb : Summable b) :
    diagonalOperator a-diagonalOperator b=diagonalOperator (fun i=>a i-b i) := by
  apply operator_ext_ket
  intro j
  simp only [ContinuousLinearMap.sub_apply,signed_diagonal_ket a ha,
    signed_diagonal_ket b hb,signed_diagonal_ket _ (ha.sub hb),Complex.ofReal_sub,sub_smul]

theorem signed_diagonal_distance {ι : Type*} [DecidableEq ι]
    (a b : ι → ℝ) (ha : Summable a) (hb : Summable b) :
    IsFockTraceClass (diagonalOperator a-diagonalOperator b) ∧
    fockTraceNorm (diagonalOperator a-diagonalOperator b)=∑' i,|a i-b i| := by
  rw [signed_diagonal_sub a b ha hb]
  exact signed_diagonal_trace_class_norm _ (ha.sub hb)


/-- The signed thermal spectral ratio. It may be negative. -/
def signedGaussianRatio (nu : ℝ) : ℝ := (2*nu-1)/(2*nu+1)
def signedGaussianWeight (nu : ℝ) (k : ℕ) : ℝ :=
  (2/(2*nu+1))*signedGaussianRatio nu^k

/-- This is a trace-one SELF-ADJOINT operator, not always a density state. -/
def signedGaussianOperator (nu : ℝ) : FockOperator ℕ :=
  diagonalOperator (signedGaussianWeight nu)

lemma signed_gaussian_ratio_range {nu : ℝ} (hn : 0<nu) :
    -1<signedGaussianRatio nu ∧ signedGaussianRatio nu<1 := by
  have hd : 0<2*nu+1 := by linarith
  constructor <;> unfold signedGaussianRatio
  · apply (lt_div_iff₀ hd).mpr
    linarith
  · apply (div_lt_iff₀ hd).mpr
    linarith

lemma signed_gaussian_weight_summable {nu : ℝ} (hn : 0<nu) :
    Summable (signedGaussianWeight nu) := by
  have hr : ‖signedGaussianRatio nu‖<1 := by
    simpa only [Real.norm_eq_abs] using abs_lt.mpr (signed_gaussian_ratio_range hn)
  exact (summable_geometric_of_norm_lt_one hr).mul_left _

lemma signed_gaussian_weight_sum {nu : ℝ} (hn : 0<nu) :
    HasSum (signedGaussianWeight nu) 1 := by
  have hr : ‖signedGaussianRatio nu‖<1 := by
    simpa only [Real.norm_eq_abs] using abs_lt.mpr (signed_gaussian_ratio_range hn)
  have hs := (hasSum_geometric_of_norm_lt_one hr).mul_left (2/(2*nu+1))
  convert! hs using 1
  unfold signedGaussianRatio
  field_simp
  <;> ring

lemma signed_gaussian_absolute_weight_sum {nu : ℝ} (hn : 0<nu) :
    HasSum (fun k=>|signedGaussianWeight nu k|)
      ((2/(2*nu+1))/(1-|signedGaussianRatio nu|)) := by
  have hq := abs_lt.mpr (signed_gaussian_ratio_range hn)
  have ha : 0≤2/(2*nu+1) := by positivity
  have hs := (hasSum_geometric_of_lt_one (abs_nonneg (signedGaussianRatio nu)) hq).mul_left (2/(2*nu+1))
  convert! hs using 1
  · funext k
    rw [signedGaussianWeight,abs_mul,abs_pow,abs_of_nonneg ha]

/-- Exact CFC trace norm of the actual signed geometric operator. -/
theorem signed_gaussian_operator_trace_norm {nu : ℝ} (hn : 0<nu) :
    IsSelfAdjoint (signedGaussianOperator nu) ∧
    IsFockTraceClass (signedGaussianOperator nu) ∧
    fockTrace (signedGaussianOperator nu)=1 ∧
    fockTraceNorm (signedGaussianOperator nu)=max 1 (1/(2*nu)) := by
  have hs := signed_gaussian_weight_summable hn
  have htrace := (signed_diagonal_trace _ hs).2
  rw [(signed_gaussian_weight_sum hn).tsum_eq] at htrace
  refine ⟨signed_diagonal_selfadjoint _ hs,(signed_diagonal_trace_class_norm _ hs).1,htrace,?_⟩
  rw [signedGaussianOperator,(signed_diagonal_trace_class_norm _ hs).2,
    (signed_gaussian_absolute_weight_sum hn).tsum_eq]
  have hd : 0<2*nu+1 := by linarith
  have hn2 : 0<2*nu := by positivity
  by_cases hh : 1/2≤nu
  · have hq : 0≤signedGaussianRatio nu := div_nonneg (by linarith) hd.le
    have hb : 1/(2*nu)≤1 := (div_le_one hn2).mpr (by linarith)
    rw [abs_of_nonneg hq,max_eq_left hb]
    unfold signedGaussianRatio
    field_simp [hn.ne']
    <;> ring_nf <;> simp [hn.ne']
  · have hq : signedGaussianRatio nu≤0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    have hb : 1≤1/(2*nu) := (one_le_div hn2).mpr (by linarith)
    rw [abs_of_nonpos hq,max_eq_right hb]
    unfold signedGaussianRatio
    field_simp [hn.ne']
    <;> ring_nf <;> simp [hn.ne']

/-- The alternating-sign branch is deliberately not packaged as a density. -/
theorem signed_gaussian_operator_positive_iff {nu : ℝ} (hn : 0<nu) :
    0≤signedGaussianOperator nu ↔ 1/2≤nu := by
  rw [signedGaussianOperator,signed_diagonal_nonneg_iff _ (signed_gaussian_weight_summable hn)]
  have hd : 0<2*nu+1 := by linarith
  constructor
  · intro h
    have h1 := h 1
    simp only [signedGaussianWeight,pow_one,signedGaussianRatio] at h1
    have hq : 0≤(2*nu-1)/(2*nu+1) := nonneg_of_mul_nonneg_right h1 (div_pos (by norm_num) hd)
    have hnum := (le_div_iff₀ hd).mp hq
    linarith
  · intro hh k
    unfold signedGaussianWeight
    apply mul_nonneg (div_nonneg (by norm_num) hd.le)
    apply pow_nonneg
    exact div_nonneg (by linarith) hd.le

/-- Natural logarithms, with trace norm computed from an actual operator. -/
theorem signed_gaussian_operator_log_norm {nu : ℝ} (hn : 0<nu) :
    Real.log (fockTraceNorm (signedGaussianOperator nu))=max 0 (-Real.log (2*nu)) := by
  rw [(signed_gaussian_operator_trace_norm hn).2.2.2]
  have hn2 : 0<2*nu := by positivity
  by_cases hh : 1≤2*nu
  · have hb : 1/(2*nu)≤1 := (div_le_one hn2).mpr hh
    rw [max_eq_left hb,Real.log_one,max_eq_left (neg_nonpos.mpr (Real.log_nonneg hh))]
  · have hb : 1≤1/(2*nu) := (one_le_div hn2).mpr (le_of_not_ge hh)
    have hl : 0≤-Real.log (2*nu) := neg_nonneg.mpr (Real.log_nonpos hn2.le (le_of_not_ge hh))
    rw [max_eq_right hb,max_eq_right hl,one_div,Real.log_inv]

/-- Two signed spectral modes on the actual two-mode Fock space. Identifying
this operator with a physical channel OUTPUT still requires a separate
characteristic-function/Williamson unitary theorem. -/
def signedGaussianPair (nu mu : ℝ) : FockOperator (ℕ × ℕ) :=
  diagonalOperator (fun p=>signedGaussianWeight nu p.1*signedGaussianWeight mu p.2)

theorem signed_gaussian_pair_trace_norm {nu mu : ℝ} (hn : 0<nu) (hm : 0<mu) :
    IsSelfAdjoint (signedGaussianPair nu mu) ∧ IsFockTraceClass (signedGaussianPair nu mu) ∧
    fockTrace (signedGaussianPair nu mu)=1 ∧
    fockTraceNorm (signedGaussianPair nu mu)=max 1 (1/(2*nu))*max 1 (1/(2*mu)) := by
  have hs := signed_gaussian_weight_summable hn
  have ht := signed_gaussian_weight_summable hm
  have hp := summable_mul_of_summable_norm hs.norm ht.norm
  have ha : Summable (fun k=>|signedGaussianWeight nu k|) := by simpa only [Real.norm_eq_abs] using hs.norm
  have hb : Summable (fun k=>|signedGaussianWeight mu k|) := by simpa only [Real.norm_eq_abs] using ht.norm
  have hprod := summable_mul_of_summable_norm ha.norm hb.norm
  have htrace := (signed_diagonal_trace _ hp).2
  rw [← hs.tsum_mul_tsum ht hp,(signed_gaussian_weight_sum hn).tsum_eq,
    (signed_gaussian_weight_sum hm).tsum_eq,one_mul] at htrace
  refine ⟨signed_diagonal_selfadjoint _ hp,(signed_diagonal_trace_class_norm _ hp).1,htrace,?_⟩
  rw [signedGaussianPair,(signed_diagonal_trace_class_norm _ hp).2]
  simp only [abs_mul]
  rw [← ha.tsum_mul_tsum hb hprod]
  rw [← (signed_diagonal_trace_class_norm _ hs).2,← (signed_diagonal_trace_class_norm _ ht).2]
  exact congrArg₂ (· * ·) (signed_gaussian_operator_trace_norm hn).2.2.2
    (signed_gaussian_operator_trace_norm hm).2.2.2

theorem signed_gaussian_pair_log_norm {nu mu : ℝ} (hn : 0<nu) (hm : 0<mu) :
    Real.log (fockTraceNorm (signedGaussianPair nu mu))=
      max 0 (-Real.log (2*nu))+max 0 (-Real.log (2*mu)) := by
  rw [(signed_gaussian_pair_trace_norm hn hm).2.2.2,
    Real.log_mul (by positivity) (by positivity)]
  rw [← (signed_gaussian_operator_trace_norm hn).2.2.2,
    ← (signed_gaussian_operator_trace_norm hm).2.2.2,
    signed_gaussian_operator_log_norm hn,signed_gaussian_operator_log_norm hm]

end Inflation.Bosonic

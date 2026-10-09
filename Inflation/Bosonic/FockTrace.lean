import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! Concrete countable-mode Hilbert operators. The trace-class criterion uses
summability of the diagonal of the actual CFC absolute value, not a declared
closed formula for a trace norm. All later uses supply this summability proof.
Partial transpose will be a matrix-coefficient relation with a proved domain,
not an everywhere continuous map in the trace norm. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal CStarAlgebra NonUnitalContinuousFunctionalCalculus

abbrev FockSpace (ι : Type*) := lp (fun _ : ι => ℂ) 2
abbrev FockOperator (ι : Type*) := FockSpace ι →L[ℂ] FockSpace ι

noncomputable instance fockRealCFC (ι : Type*) :
    NonUnitalContinuousFunctionalCalculus ℝ (FockOperator ι) IsSelfAdjoint := by
  convert! (IsSelfAdjoint.instNonUnitalContinuousFunctionalCalculus (A:=FockOperator ι))


noncomputable def fockBasis (ι : Type*) : HilbertBasis ι ℂ (FockSpace ι) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

noncomputable def ket {ι : Type*} (i : ι) : FockSpace ι := fockBasis ι i

@[simp] theorem ket_norm {ι : Type*} (i : ι) : ‖ket i‖=1 :=
  (fockBasis ι).orthonormal.norm_eq_one i

@[simp] theorem ket_inner {ι : Type*} (i : ι) (x : FockSpace ι) :
    inner ℂ (ket i) x=x i := by
  exact ((fockBasis ι).repr_apply_apply x i).symm

@[simp] theorem inner_ket {ι : Type*} (x : FockSpace ι) (i : ι) :
    inner ℂ x (ket i)=star (x i) := by rw [← inner_conj_symm,ket_inner]; rfl

@[simp] theorem ket_apply {ι : Type*} [DecidableEq ι] (i j : ι) :
    ket i j=if i=j then 1 else 0 := by
  rw [← ket_inner j (ket i)]
  exact (orthonormal_iff_ite.mp (fockBasis ι).orthonormal j i).trans (by
    by_cases h : i=j
    · simp [h]
    · simp [h,Ne.symm h])

/-- Equality on all countably many Fock kets determines the bounded operator. -/
theorem operator_ext_ket {ι : Type*} {T S : FockOperator ι}
    (h : ∀ i, T (ket i)=S (ket i)) : T=S := by
  apply ContinuousLinearMap.ext
  intro x
  have hx : HasSum (fun i => (x i) • ket i) x := (fockBasis ι).hasSum_repr x
  have hT := T.hasSum hx
  have hS := S.hasSum hx
  simp only [map_smul,h] at hT hS
  exact hT.unique hS

/-- Diagonal trace in the canonical Fock Hilbert basis. -/
noncomputable def fockTrace {ι : Type*} (T : FockOperator ι) : ℂ :=
  ∑' i, inner ℂ (ket i) (T (ket i))

/-- The usual diagonal summability criterion applied to |T| = sqrt(T* T).
The positivity is supplied by CFC; no eigenvalue or trace formula is an input. -/
def IsFockTraceClass {ι : Type*} (T : FockOperator ι) : Prop :=
  Summable (fun i => (inner ℂ (ket i) (CFC.abs T (ket i))).re)

noncomputable def fockTraceNorm {ι : Type*} (T : FockOperator ι) : ℝ :=
  ∑' i, (inner ℂ (ket i) (CFC.abs T (ket i))).re

lemma fock_abs_diagonal_nonneg {ι : Type*} (T : FockOperator ι) (i : ι) :
    0≤(inner ℂ (ket i) (CFC.abs T (ket i))).re :=
  (ContinuousLinearMap.nonneg_iff_isPositive _).mp (CFC.abs_nonneg T)
    |>.re_inner_nonneg_right (ket i)

lemma fock_trace_norm_nonneg {ι : Type*} (T : FockOperator ι) : 0≤fockTraceNorm T :=
  tsum_nonneg (fock_abs_diagonal_nonneg T)

lemma rank_one_nonneg {ι : Type*} (x : FockSpace ι) :
    0≤InnerProductSpace.rankOne ℂ x x :=
  (ContinuousLinearMap.nonneg_iff_isPositive _).mpr (isPositive_rankOne_self x)

lemma rank_one_abs {ι : Type*} (x : FockSpace ι) :
    CFC.abs (rankOne ℂ x x)=rankOne ℂ x x := CFC.abs_of_nonneg _ (rank_one_nonneg x)

lemma rank_one_diagonal {ι : Type*} (x : FockSpace ι) (i : ι) :
    inner ℂ (ket i) (rankOne ℂ x x (ket i))=(‖x i‖^2 : ℝ) := by
  simp only [rankOne_apply,inner_smul_right,ket_inner,inner_ket]
  rw [mul_comm]
  simpa only [Complex.normSq_eq_norm_sq,Complex.star_def] using Complex.mul_conj (x i)

/-- Rank-one density operators are genuine trace-class operators on the
infinite-dimensional Fock space, including vectors with infinite support. -/
theorem rank_one_trace_class {ι : Type*} (x : FockSpace ι) :
    IsFockTraceClass (rankOne ℂ x x) := by
  unfold IsFockTraceClass
  simp only [rank_one_abs,rank_one_diagonal,Complex.ofReal_re]
  simpa using (lp.memℓp x).summable (by norm_num : 0<(2:ℝ≥0∞).toReal)

theorem rank_one_trace_norm {ι : Type*} (x : FockSpace ι) :
    fockTraceNorm (rankOne ℂ x x)=‖x‖^2 := by
  unfold fockTraceNorm
  simp only [rank_one_abs,rank_one_diagonal,Complex.ofReal_re]
  simpa using (lp.norm_rpow_eq_tsum (by norm_num : 0<(2:ℝ≥0∞).toReal) x).symm

/-- Coordinate matrix units as actual bounded operators, not finite matrices. -/
noncomputable def matrixUnit {ι : Type*} (i j : ι) : FockOperator ι :=
  rankOne ℂ (ket i) (ket j)

@[simp] theorem matrix_unit_norm {ι : Type*} (i j : ι) : ‖matrixUnit i j‖=1 := by
  simp [matrixUnit]

@[simp] theorem matrix_unit_ket {ι : Type*} [DecidableEq ι] (i j k : ι) :
    matrixUnit i j (ket k)=if j=k then ket i else 0 := by
  simp only [matrixUnit,rankOne_apply,ket_inner,ket_apply]
  by_cases h : j=k
  · simp [h]
  · simp [h,Ne.symm h]

/-- An absolutely summable matrix-unit series is built in the Banach space
of actual bounded Hilbert operators. -/
theorem matrix_unit_series_summable {ι κ : Type*} (a : κ → ℝ)
    (ha : Summable a) (hn : ∀ k, 0≤a k) (f g : κ → ι) :
    Summable (fun k => (a k : ℂ) • matrixUnit (f k) (g k)) := by
  apply Summable.of_norm
  simpa only [norm_smul,matrix_unit_norm,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (hn _)] using ha

noncomputable def diagonalOperator {ι : Type*} (a : ι → ℝ) : FockOperator ι :=
  ∑' i, (a i : ℂ) • matrixUnit i i

lemma diagonal_operator_ket {ι : Type*} [DecidableEq ι] (a : ι → ℝ)
    (ha : Summable a) (hn : ∀ i, 0≤a i) (j : ι) :
    diagonalOperator a (ket j)=(a j : ℂ) • ket j := by
  have hs := matrix_unit_series_summable a ha hn id id
  have he := (ContinuousLinearMap.apply ℂ (FockSpace ι) (ket j)).map_tsum hs
  change ((ContinuousLinearMap.apply ℂ (FockSpace ι) (ket j)) (∑' k, (a k : ℂ) • matrixUnit (id k) (id k))) = _
  rw [he]
  simp only [ContinuousLinearMap.apply_apply,ContinuousLinearMap.smul_apply,
    matrix_unit_ket,smul_ite,smul_zero]
  exact tsum_ite_eq j _

lemma diagonal_operator_nonneg {ι : Type*} (a : ι → ℝ)
    (ha : Summable a) (hn : ∀ i, 0≤a i) : 0≤diagonalOperator a := by
  apply tsum_nonneg
  intro i
  exact smul_nonneg ((by exact_mod_cast hn i : (0:ℂ) ≤ (a i : ℂ))) (rank_one_nonneg (ket i))

lemma diagonal_operator_trace_norm {ι : Type*} [DecidableEq ι] (a : ι → ℝ)
    (ha : Summable a) (hn : ∀ i, 0≤a i) :
    IsFockTraceClass (diagonalOperator a) ∧ fockTraceNorm (diagonalOperator a)=∑' i,a i := by
  have he : ∀ i, (inner ℂ (ket i) (CFC.abs (diagonalOperator a) (ket i))).re=a i := by
    intro i
    rw [CFC.abs_of_nonneg _ (diagonal_operator_nonneg a ha hn),diagonal_operator_ket a ha hn]
    rw [inner_smul_right]
    have hh : inner ℂ (ket i : FockSpace ι) (ket i)=1 := by simp
    rw [hh,mul_one]
    rfl
  exact ⟨by simpa only [IsFockTraceClass,he] using ha,by simp only [fockTraceNorm,he]⟩


/-- Absolutely summable weighted permutation of the infinite Fock basis. -/
noncomputable def weightedPermutation {ι : Type*} (e : ι ≃ ι) (a : ι → ℝ) : FockOperator ι :=
  ∑' i, (a i : ℂ) • matrixUnit (e i) i

lemma weighted_permutation_ket {ι : Type*} [DecidableEq ι] (e : ι ≃ ι)
    (a : ι → ℝ) (ha : Summable a) (hn : ∀ i, 0 ≤ a i) (j : ι) :
    weightedPermutation e a (ket j) = (a j : ℂ) • ket (e j) := by
  have hs := matrix_unit_series_summable a ha hn e id
  have he := (ContinuousLinearMap.apply ℂ (FockSpace ι) (ket j)).map_tsum hs
  change ((ContinuousLinearMap.apply ℂ (FockSpace ι) (ket j))
    (∑' i, (a i : ℂ) • matrixUnit (e i) (id i))) = _
  rw [he]
  simp only [ContinuousLinearMap.apply_apply,ContinuousLinearMap.smul_apply,
    matrix_unit_ket,smul_ite,smul_zero,id_eq]
  exact tsum_ite_eq j _

lemma weighted_permutation_adjoint_ket {ι : Type*} [DecidableEq ι] (e : ι ≃ ι)
    (a : ι → ℝ) (ha : Summable a) (hn : ∀ i, 0 ≤ a i) (j : ι) :
    star (weightedPermutation e a) (ket (e j)) = (a j : ℂ) • ket j := by
  apply lp.ext
  funext k
  rw [← ket_inner k,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,weighted_permutation_ket e a ha hn]
  simp only [inner_smul_left,ket_inner,ket_apply,lp.coeFn_smul,Pi.smul_apply,
    smul_eq_mul,Complex.star_def,Complex.conj_ofReal]
  by_cases h : k=j
  · simp [h]
  · simp [h,Ne.symm h,e.injective.ne h]

/-- The absolute value is identified by the positive-square-root uniqueness
in the actual bounded-operator CFC, not by defining a trace norm from weights. -/
theorem weighted_permutation_abs {ι : Type*} [DecidableEq ι] (e : ι ≃ ι)
    (a : ι → ℝ) (ha : Summable a) (hn : ∀ i, 0 ≤ a i) :
    CFC.abs (weightedPermutation e a) = diagonalOperator a := by
  rw [CFC.abs,CFC.sqrt_eq_iff _ _ (star_mul_self_nonneg _)
    (diagonal_operator_nonneg a ha hn)]
  apply operator_ext_ket
  intro j
  simp only [ContinuousLinearMap.mul_apply,diagonal_operator_ket a ha hn,
    weighted_permutation_ket e a ha hn,map_smul,weighted_permutation_adjoint_ket e a ha hn]

/-- Concrete trace-class membership and exact trace norm of weighted
permutations; valid in the infinite-dimensional countable Fock space. -/
theorem weighted_permutation_trace_class_norm {ι : Type*} [DecidableEq ι] (e : ι ≃ ι)
    (a : ι → ℝ) (ha : Summable a) (hn : ∀ i, 0 ≤ a i) :
    IsFockTraceClass (weightedPermutation e a) ∧
      fockTraceNorm (weightedPermutation e a) = ∑' i, a i := by
  have he : ∀ i, (inner ℂ (ket i) (CFC.abs (weightedPermutation e a) (ket i))).re = a i := by
    intro i
    rw [weighted_permutation_abs e a ha hn,diagonal_operator_ket a ha hn]
    rw [inner_smul_right]
    have hh : inner ℂ (ket i : FockSpace ι) (ket i)=1 := by simp
    rw [hh,mul_one]
    rfl
  exact ⟨by simpa only [IsFockTraceClass,he] using ha,by simp only [fockTraceNorm,he]⟩

/-- Matrix-coefficient partial transposition is a relation. Its existence
is proved separately for each domain, never assumed globally trace-norm bounded. -/
def HasReferencePartialTranspose {ι κ : Type*} (T S : FockOperator (ι × κ)) : Prop :=
  ∀ i j k l, inner ℂ (ket (i,k)) (S (ket (j,l))) =
    inner ℂ (ket (i,l)) (T (ket (j,k)))


noncomputable def schmidtVector (c : ℕ → ℝ) : FockSpace (ℕ × ℕ) :=
  ∑' k, (c k : ℂ) • ket (k,k)

lemma schmidt_series_summable (c : ℕ → ℝ) (hc : Summable c) (hn : ∀ k, 0 ≤ c k) :
    Summable (fun k => (c k : ℂ) • (ket (k,k) : FockSpace (ℕ × ℕ))) := by
  apply Summable.of_norm
  simpa only [norm_smul,ket_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (hn _)] using hc

lemma schmidt_vector_coefficient (c : ℕ → ℝ) (hc : Summable c) (hn : ∀ k, 0 ≤ c k)
    (i j : ℕ) : schmidtVector c (i,j) = if i=j then (c i : ℂ) else 0 := by
  have hs := schmidt_series_summable c hc hn
  have he := (lp.evalCLM ℂ (fun _ : ℕ × ℕ => ℂ) 2 (i,j)).map_tsum hs
  change (lp.evalCLM ℂ (fun _ : ℕ × ℕ => ℂ) 2 (i,j))
    (∑' k, (c k : ℂ) • ket (k,k)) = _
  rw [he]
  change (∑' k, ((c k : ℂ) • ket (k,k)) (i,j)) = _
  simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,ket_apply,Prod.mk.injEq]
  rw [tsum_eq_single i]
  · by_cases h : i=j <;> simp [h]
  · intro k hk
    simp [hk]

/-- The physical pure state is a rank-one operator on the actual infinite
Fock space. Its positive partial transpose is not postulated. -/
noncomputable def schmidtDensity (c : ℕ → ℝ) : FockOperator (ℕ × ℕ) :=
  rankOne ℂ (schmidtVector c) (schmidtVector c)

noncomputable def schmidtPartialTranspose (c : ℕ → ℝ) : FockOperator (ℕ × ℕ) :=
  weightedPermutation (Equiv.prodComm ℕ ℕ) (fun p => c p.1*c p.2)

lemma schmidt_product_summable (c : ℕ → ℝ) (hc : Summable c) :
    Summable (fun p : ℕ × ℕ => c p.1*c p.2) := summable_mul_of_summable_norm hc.norm hc.norm

lemma schmidt_product_sum (c : ℕ → ℝ) (hc : Summable c) :
    (∑' p : ℕ × ℕ, c p.1*c p.2) = (∑' i,c i)^2 := by
  simpa only [sq] using (hc.tsum_mul_tsum hc (schmidt_product_summable c hc)).symm

lemma schmidt_partial_transpose_ket (c : ℕ → ℝ) (hc : Summable c) (hn : ∀ k, 0 ≤ c k)
    (i j : ℕ) : schmidtPartialTranspose c (ket (i,j)) = (c i*c j : ℂ) • ket (j,i) := by
  simpa only [schmidtPartialTranspose,Equiv.prodComm_apply,Prod.swap_prod_mk,Complex.ofReal_mul] using
    weighted_permutation_ket (Equiv.prodComm ℕ ℕ) _ (schmidt_product_summable c hc)
      (fun p => mul_nonneg (hn p.1) (hn p.2)) (i,j)

/-- The absolutely summable operator is the matrix-coefficient reference
partial transpose of the actual rank-one state, on its proved domain. -/
theorem schmidt_partial_transpose_correct (c : ℕ → ℝ) (hc : Summable c) (hn : ∀ k, 0 ≤ c k) :
    HasReferencePartialTranspose (schmidtDensity c) (schmidtPartialTranspose c) := by
  intro i j k l
  rw [schmidt_partial_transpose_ket c hc hn]
  simp only [inner_smul_right,ket_inner,ket_apply,schmidtDensity,rankOne_apply,
    schmidt_vector_coefficient c hc hn,inner_ket,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases hi : i=l <;> by_cases hj : j=k <;>
    simp [hi,hj,Prod.mk.injEq,eq_comm,Complex.star_def] <;> ring

/-- Exact trace norm from the CFC absolute value; not a finite truncation. -/
theorem schmidt_partial_transpose_trace_class (c : ℕ → ℝ)
    (hc : Summable c) (hn : ∀ k, 0 ≤ c k) :
    IsFockTraceClass (schmidtPartialTranspose c) ∧
      fockTraceNorm (schmidtPartialTranspose c) = (∑' k,c k)^2 := by
  have h := weighted_permutation_trace_class_norm (Equiv.prodComm ℕ ℕ)
    (fun p => c p.1*c p.2) (schmidt_product_summable c hc)
    (fun p => mul_nonneg (hn p.1) (hn p.2))
  exact ⟨h.1,h.2.trans (schmidt_product_sum c hc)⟩

/-- The geometric Schmidt coefficients used in the manuscript. -/
noncomputable def tmsvCoefficient (lam : ℝ) (k : ℕ) : ℝ := Real.sqrt (1-lam^2)*lam^k
noncomputable def tmsvParameter (n : ℝ) : ℝ := Real.sqrt (n/(n+1))

lemma tmsv_parameter_range {n : ℝ} (hn : 0<n) :
    0<tmsvParameter n ∧ tmsvParameter n<1 := by
  have hn1 : 0<n+1 := by linarith
  constructor
  · exact Real.sqrt_pos.mpr (div_pos hn hn1)
  · unfold tmsvParameter
    have hq : n/(n+1)<1 := (div_lt_one hn1).mpr (by linarith)
    nlinarith [Real.sq_sqrt (div_nonneg hn.le hn1.le),Real.sqrt_nonneg (n/(n+1))]

lemma tmsv_coefficient_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) : 0 ≤ tmsvCoefficient lam k :=
  mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hlam _)

lemma tmsv_coefficient_sum {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam<1) :
    HasSum (tmsvCoefficient lam) (Real.sqrt (1-lam^2)/(1-lam)) := by
  change HasSum (fun k : ℕ => Real.sqrt (1-lam^2)*lam^k) (Real.sqrt (1-lam^2)/(1-lam))
  simpa only [div_eq_mul_inv] using
    (hasSum_geometric_of_lt_one h0 h1).mul_left (Real.sqrt (1-lam^2))

lemma tmsv_coefficient_square {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam<1) (k : ℕ) :
    tmsvCoefficient lam k ^ 2 = (1-lam^2)*(lam^2)^k := by
  have hh : 0 ≤ 1-lam^2 := by nlinarith
  rw [tmsvCoefficient,mul_pow,Real.sq_sqrt hh,pow_right_comm]

lemma tmsv_coefficient_square_sum {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam<1) :
    HasSum (fun k => tmsvCoefficient lam k^2) 1 := by
  have hh : lam^2<1 := by nlinarith
  have hi := (hasSum_geometric_of_lt_one (sq_nonneg lam) hh).mul_left (1-lam^2)
  simpa only [tmsv_coefficient_square h0 h1,mul_inv_cancel₀ (by linarith : 1-lam^2 ≠ 0)] using hi

/-- Local number moments of the literal Schmidt series, before any
unbounded-quadrature differentiation or channel limit is taken. -/
theorem tmsv_number_expectation {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam<1) :
    HasSum (fun k : ℕ => (k:ℝ)*tmsvCoefficient lam k^2) (lam^2/(1-lam^2)) := by
  have hsq : lam^2<1 := by nlinarith
  have hi := (hasSum_coe_mul_geometric_of_norm_lt_one
    (r:=lam^2) (by simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg lam)] using hsq)).mul_left (1-lam^2)
  convert! hi using 1
  · funext k
    rw [tmsv_coefficient_square h0 h1]
    ring
  · field_simp

/-- Actual TMSV input and its proved trace-class partial transpose. -/
theorem tmsv_partial_transpose_trace_norm {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam<1) :
    HasReferencePartialTranspose (schmidtDensity (tmsvCoefficient lam))
      (schmidtPartialTranspose (tmsvCoefficient lam)) ∧
    IsFockTraceClass (schmidtDensity (tmsvCoefficient lam)) ∧
    IsFockTraceClass (schmidtPartialTranspose (tmsvCoefficient lam)) ∧
    fockTraceNorm (schmidtPartialTranspose (tmsvCoefficient lam)) = (1+lam)/(1-lam) := by
  have hc := tmsv_coefficient_sum h0 h1
  have hn := tmsv_coefficient_nonneg h0
  obtain ⟨hTC,hnorm⟩ := schmidt_partial_transpose_trace_class (tmsvCoefficient lam) hc.summable hn
  refine ⟨schmidt_partial_transpose_correct _ hc.summable hn,rank_one_trace_class _,hTC,?_⟩
  rw [hnorm,hc.tsum_eq,div_pow,Real.sq_sqrt (by nlinarith : 0 ≤ 1-lam^2)]
  field_simp [ne_of_gt (by linarith : 0<1-lam)]
  <;> ring


lemma rank_one_trace {ι : Type*} (x : FockSpace ι) :
    fockTrace (rankOne ℂ x x) = (‖x‖^2 : ℝ) := by
  have hs : Summable (fun i => ‖x i‖^2) := by
    simpa using (lp.memℓp x).summable (by norm_num : 0 < (2:ℝ≥0∞).toReal)
  have he := Complex.ofRealCLM.map_tsum hs
  have hh : ‖x‖^2 = ∑' i, ‖x i‖^2 := by
    simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2:ℝ≥0∞).toReal) x
  calc
    fockTrace (rankOne ℂ x x) = ∑' i, ((‖x i‖^2 : ℝ):ℂ) :=
      tsum_congr (rank_one_diagonal x)
    _ = ((∑' i, ‖x i‖^2 : ℝ):ℂ) := he.symm
    _ = ((‖x‖^2 : ℝ):ℂ) := congrArg (fun t : ℝ => (t:ℂ)) hh.symm

lemma schmidt_vector_norm_square (c : ℕ → ℝ) (hc : Summable c) (hn : ∀ k, 0 ≤ c k) :
    ‖schmidtVector c‖^2 = ∑' k, c k^2 := by
  have hs := schmidt_series_summable c hc hn
  have hseries : HasSum (fun k => (c k : ℂ) • ket (k,k)) (schmidtVector c) := hs.hasSum
  have hi := (innerSL ℂ (schmidtVector c)).hasSum hseries
  have hr := Complex.reCLM.hasSum hi
  have he : ∀ k, Complex.reCLM (innerSL ℂ (schmidtVector c) ((c k : ℂ) • ket (k,k))) = c k^2 := by
    intro k
    simp [inner_smul_right,inner_ket,schmidt_vector_coefficient c hc hn,Complex.star_def,pow_two]
  simp only [he] at hr
  have hval : Complex.reCLM (innerSL ℂ (schmidtVector c) (schmidtVector c)) =
      ‖schmidtVector c‖^2 := by
    change (inner ℂ (schmidtVector c) (schmidtVector c)).re=‖schmidtVector c‖^2
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [hval] at hr
  exact hr.tsum_eq.symm

/-- Norm-one TMSV vector and trace-one positive density operator are proved
for infinite support, not for normalized finite-rank approximants. -/
theorem tmsv_state_normalized {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam<1) :
    ‖schmidtVector (tmsvCoefficient lam)‖ = 1 ∧
    0 ≤ schmidtDensity (tmsvCoefficient lam) ∧
    fockTrace (schmidtDensity (tmsvCoefficient lam)) = 1 ∧
    fockTraceNorm (schmidtDensity (tmsvCoefficient lam)) = 1 := by
  have hc := tmsv_coefficient_sum h0 h1
  have hn := tmsv_coefficient_nonneg h0
  have hs := schmidt_vector_norm_square _ hc.summable hn
  rw [(tmsv_coefficient_square_sum h0 h1).tsum_eq] at hs
  have hnorm : ‖schmidtVector (tmsvCoefficient lam)‖=1 := by
    nlinarith [norm_nonneg (schmidtVector (tmsvCoefficient lam))]
  refine ⟨hnorm,rank_one_nonneg _,?_,?_⟩
  · change fockTrace (rankOne ℂ _ _) = _
    rw [rank_one_trace,hnorm]
    norm_num
  · change fockTraceNorm (rankOne ℂ _ _) = _
    rw [rank_one_trace_norm,hnorm]
    norm_num

/-- The energy parameter in the source is the local number expectation of
these same Schmidt amplitudes. -/
theorem tmsv_source_number_expectation {n : ℝ} (hn : 0<n) :
    HasSum (fun k : ℕ => (k:ℝ)*tmsvCoefficient (tmsvParameter n) k^2) n := by
  obtain ⟨h0,h1⟩ := tmsv_parameter_range hn
  have he := tmsv_number_expectation h0.le h1
  have hs : tmsvParameter n^2=n/(n+1) := Real.sq_sqrt (by positivity)
  have hv : tmsvParameter n^2/(1-tmsvParameter n^2)=n := by
    rw [hs]
    field_simp
    <;> ring
  rwa [hv] at he

/-- Logarithmic negativity of the input uses the manuscript's natural log. -/
theorem tmsv_input_log_negativity_positive {lam : ℝ} (h0 : 0<lam) (h1 : lam<1) :
    0 < Real.log (fockTraceNorm (schmidtPartialTranspose (tmsvCoefficient lam))) := by
  rw [(tmsv_partial_transpose_trace_norm h0.le h1).2.2.2]
  apply Real.log_pos
  exact (one_lt_div (by linarith : 0<1-lam)).mpr (by linarith)


noncomputable def truncateSchmidt (c : ℕ → ℝ) (K : ℕ) (i : ℕ) : ℝ :=
  if i<K then c i else 0

lemma truncate_schmidt_summable (c : ℕ → ℝ) (K : ℕ) : Summable (truncateSchmidt c K) := by
  apply summable_of_ne_finset_zero (s:=Finset.range K)
  intro i hi
  simp only [Finset.mem_range] at hi
  exact if_neg hi

lemma truncate_schmidt_nonneg (c : ℕ → ℝ) (hn : ∀ i,0 ≤ c i) (K i : ℕ) :
    0 ≤ truncateSchmidt c K i := by
  unfold truncateSchmidt
  split_ifs
  · exact hn i
  · exact le_rfl

lemma truncate_schmidt_le (c : ℕ → ℝ) (hn : ∀ i,0 ≤ c i) (K i : ℕ) :
    truncateSchmidt c K i ≤ c i := by unfold truncateSchmidt; split_ifs <;> simp_all

lemma truncate_schmidt_sum (c : ℕ → ℝ) (K : ℕ) :
    (∑' i,truncateSchmidt c K i) = ∑ i∈Finset.range K,c i := by
  rw [tsum_eq_sum (s:=Finset.range K)]
  · apply Finset.sum_congr rfl
    intro i hi
    simp [truncateSchmidt,Finset.mem_range.mp hi]
  · intro i hi
    simp only [Finset.mem_range] at hi
    exact if_neg hi

/-- Difference of two positive weighted permutations is again constructed
from a summable weight. The exact trace-norm loss is not a continuity claim
about a globally defined partial transpose. -/
lemma weighted_permutation_sub_norm {ι : Type*} [DecidableEq ι] (e : ι ≃ ι)
    (a b : ι → ℝ) (ha : Summable a) (hb : Summable b)
    (han : ∀ i,0 ≤ a i) (hbn : ∀ i,0 ≤ b i) (hle : ∀ i,b i ≤ a i) :
    IsFockTraceClass (weightedPermutation e a-weightedPermutation e b) ∧
    fockTraceNorm (weightedPermutation e a-weightedPermutation e b) = (∑' i,a i)-(∑' i,b i) := by
  have hd : Summable (fun i=>a i-b i) := ha.sub hb
  have hdn : ∀ i,0 ≤ a i-b i := fun i=>sub_nonneg.mpr (hle i)
  have he : weightedPermutation e a-weightedPermutation e b =
      weightedPermutation e (fun i=>a i-b i) := by
    apply operator_ext_ket
    intro i
    simp only [ContinuousLinearMap.sub_apply,weighted_permutation_ket e a ha han,
      weighted_permutation_ket e b hb hbn,weighted_permutation_ket e _ hd hdn,
      Complex.ofReal_sub,sub_smul]
  rw [he]
  have hh := weighted_permutation_trace_class_norm e _ hd hdn
  exact ⟨hh.1,hh.2.trans (ha.tsum_sub hb)⟩

/-- Unnormalized Schmidt truncation with its actual trace-class PT error. -/
theorem schmidt_partial_transpose_truncation (c : ℕ → ℝ)
    (hc : Summable c) (hn : ∀ i,0 ≤ c i) (K : ℕ) :
    IsFockTraceClass (schmidtPartialTranspose c-schmidtPartialTranspose (truncateSchmidt c K)) ∧
    fockTraceNorm (schmidtPartialTranspose c-schmidtPartialTranspose (truncateSchmidt c K)) =
      (∑' i,c i)^2-(∑ i∈Finset.range K,c i)^2 := by
  have htc := truncate_schmidt_summable c K
  have htn := truncate_schmidt_nonneg c hn K
  have hh := weighted_permutation_sub_norm (Equiv.prodComm ℕ ℕ)
    (fun p=>c p.1*c p.2) (fun p=>truncateSchmidt c K p.1*truncateSchmidt c K p.2)
    (schmidt_product_summable c hc) (schmidt_product_summable _ htc)
    (fun p=>mul_nonneg (hn p.1) (hn p.2)) (fun p=>mul_nonneg (htn p.1) (htn p.2))
    (fun p=>mul_le_mul (truncate_schmidt_le c hn K p.1) (truncate_schmidt_le c hn K p.2)
      (htn p.2) (hn p.1))
  rw [schmidt_product_sum c hc,schmidt_product_sum _ htc,truncate_schmidt_sum c K] at hh
  exact hh

lemma tmsv_coefficient_prefix {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam<1) (K : ℕ) :
    (∑ i∈Finset.range K,tmsvCoefficient lam i) =
      (Real.sqrt (1-lam^2)/(1-lam))*(1-lam^K) := by
  have hd : 1-lam ≠ 0 := by linarith
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ,ih]
    unfold tmsvCoefficient
    rw [pow_succ]
    field_simp
    <;> ring

lemma tmsv_square_prefix {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam<1) (K : ℕ) :
    (∑ i∈Finset.range K,tmsvCoefficient lam i^2) = 1-(lam^2)^K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ,ih,tmsv_coefficient_square h0 h1,pow_succ]
    ring

/-- The exact source tail for unnormalized rank-one truncations. Its
membership and norm are derived from actual bounded operators and their CFC
absolute values, so no unjustified partial-transpose continuity is used. -/
theorem tmsv_partial_transpose_truncation_exact {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam<1) (K : ℕ) :
    IsFockTraceClass (schmidtPartialTranspose (tmsvCoefficient lam)-
      schmidtPartialTranspose (truncateSchmidt (tmsvCoefficient lam) K)) ∧
    fockTraceNorm (schmidtPartialTranspose (tmsvCoefficient lam)-
      schmidtPartialTranspose (truncateSchmidt (tmsvCoefficient lam) K)) =
      ((1+lam)/(1-lam))*(2*lam^K-lam^(2*K)) ∧
    fockTraceNorm (schmidtPartialTranspose (tmsvCoefficient lam)-
      schmidtPartialTranspose (truncateSchmidt (tmsvCoefficient lam) K)) ≤
      2*((1+lam)/(1-lam))*lam^K := by
  have hc := tmsv_coefficient_sum h0 h1
  have hh := schmidt_partial_transpose_truncation _ hc.summable (tmsv_coefficient_nonneg h0) K
  have hA : (Real.sqrt (1-lam^2)/(1-lam))^2=(1+lam)/(1-lam) := by
    rw [div_pow,Real.sq_sqrt (by nlinarith : 0 ≤ 1-lam^2)]
    field_simp [ne_of_gt (by linarith : 0<1-lam)]
    <;> ring
  have he := hh.2
  rw [hc.tsum_eq,tmsv_coefficient_prefix h0 h1,mul_pow,hA] at he
  have hpow : lam^(2*K)=(lam^K)^2 := by rw [mul_comm 2 K,pow_mul]
  have heq : fockTraceNorm (schmidtPartialTranspose (tmsvCoefficient lam)-
      schmidtPartialTranspose (truncateSchmidt (tmsvCoefficient lam) K)) =
      ((1+lam)/(1-lam))*(2*lam^K-lam^(2*K)) := by rw [he,hpow]; ring
  refine ⟨hh.1,heq,?_⟩
  rw [heq]
  have hpos : 0 ≤ (1+lam)/(1-lam) := div_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg hpos (pow_nonneg h0 (2*K))]

/-- The actual partial transposes of these unnormalized truncations converge
in trace norm on the TMSV domain, without a global bounded transpose map. -/
theorem tmsv_partial_transpose_truncation_limit {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam<1) :
    Tendsto (fun K=>fockTraceNorm (schmidtPartialTranspose (tmsvCoefficient lam)-
      schmidtPartialTranspose (truncateSchmidt (tmsvCoefficient lam) K))) atTop (𝓝 (0:ℝ)) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul (2*((1+lam)/(1-lam)))
  simp only [mul_zero] at ht
  apply squeeze_zero (fun K=>fock_trace_norm_nonneg _) (fun K=>(tmsv_partial_transpose_truncation_exact h0 h1 K).2.2) ht

end Inflation.Bosonic

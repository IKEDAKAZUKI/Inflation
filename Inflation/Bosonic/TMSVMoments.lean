import Inflation.Bosonic.TMSVDomain

/-! Domain and moment checks for the actual infinite-support TMSV input.
These are not a claim that a Gaussian output channel has already been built. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal CStarAlgebra NonUnitalContinuousFunctionalCalculus

/-- The matrix-coefficient transpose, when it exists as a bounded operator,
is unique. No continuity in the trace norm is assumed. -/
theorem reference_partial_transpose_unique {ι κ : Type*}
    {T S U : FockOperator (ι × κ)} (hS : HasReferencePartialTranspose T S)
    (hU : HasReferencePartialTranspose T U) : S=U := by
  apply operator_ext_ket
  rintro ⟨j,l⟩
  apply lp.ext
  funext p
  rcases p with ⟨i,k⟩
  rw [← ket_inner (i,k),← ket_inner (i,k)]
  exact (hS i j k l).trans (hU i j k l).symm

theorem schmidt_partial_transpose_selfadjoint (c : ℕ → ℝ)
    (hc : Summable c) (hn : ∀ k,0≤c k) : IsSelfAdjoint (schmidtPartialTranspose c) := by
  apply operator_ext_ket
  rintro ⟨i,j⟩
  have ha := weighted_permutation_adjoint_ket (Equiv.prodComm ℕ ℕ)
    (fun p=>c p.1*c p.2) (schmidt_product_summable c hc)
    (fun p=>mul_nonneg (hn p.1) (hn p.2)) (j,i)
  rw [schmidt_partial_transpose_ket c hc hn]
  simpa only [schmidtPartialTranspose,Equiv.prodComm_apply,Prod.swap_prod_mk,
    Complex.ofReal_mul,mul_comm] using ha

lemma schmidt_density_diagonal (c : ℕ → ℝ) (hc : Summable c) (hn : ∀ k,0≤c k)
    (i j : ℕ) : (inner ℂ (ket (i,j)) (schmidtDensity c (ket (i,j)))).re =
      if i=j then c i^2 else 0 := by
  rw [schmidtDensity,rank_one_diagonal,schmidt_vector_coefficient c hc hn]
  by_cases hij : i=j
  · simp [hij,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    norm_cast
  · simp [hij]

/-- Number moments use the spectral basis of the actual density operator. -/
def HasFockNumberMoment (T : FockOperator (ℕ × ℕ)) (side : Bool) (v : ℝ) : Prop :=
  HasSum (fun p : ℕ × ℕ => (if side then (p.1:ℝ) else (p.2:ℝ))*
    (inner ℂ (ket p) (T (ket p))).re) v

lemma diagonal_pair_hasSum (a : ℕ → ℝ) {v : ℝ} (ha : HasSum a v) :
    HasSum (fun p : ℕ × ℕ => if p.1=p.2 then a p.1 else 0) v := by
  have hinj : Function.Injective (fun i : ℕ=>(i,i)) := by
    intro i j hij
    exact congrArg Prod.fst hij
  apply (hinj.hasSum_iff (f:=fun p : ℕ × ℕ=>if p.1=p.2 then a p.1 else 0) ?_).mp
  · simpa only [Function.comp_def,ite_true] using ha
  · rintro ⟨i,j⟩ hnot
    have hij : i≠j := by
      intro he
      apply hnot
      exact ⟨i,by simp [he]⟩
    exact if_neg hij

/-- Both local number expectations of the actual input equal the source n.
This is a convergent spectral expectation, not a covariance-only assignment. -/
theorem source_tmsv_both_number_moments (n : ℝ) (hn : 0<n) :
    HasFockNumberMoment (sourceTMSV n hn).operator true n ∧
    HasFockNumberMoment (sourceTMSV n hn).operator false n := by
  obtain ⟨h0,h1⟩ := tmsv_parameter_range hn
  have hc := (tmsv_coefficient_sum h0.le h1).summable
  have hcn := tmsv_coefficient_nonneg h0.le
  have hs := diagonal_pair_hasSum _ (tmsv_source_number_expectation hn)
  constructor
  · unfold HasFockNumberMoment
    convert! hs using 1
    funext p
    rcases p with ⟨i,j⟩
    dsimp [sourceTMSV]
    rw [schmidt_density_diagonal _ hc hcn]
    split_ifs <;> simp_all
  · unfold HasFockNumberMoment
    convert! hs using 1
    funext p
    rcases p with ⟨i,j⟩
    dsimp [sourceTMSV]
    rw [schmidt_density_diagonal _ hc hcn]
    split_ifs <;> simp_all

/-- A polynomially weighted geometric series is summable before it is used
to control domains of unbounded quadratures. -/
lemma tmsv_weighted_schmidt_summable {lam : ℝ} (h0 : 0≤lam) (h1 : lam<1) :
    Summable (fun k : ℕ=>(k+1:ℝ)^2*tmsvCoefficient lam k) := by
  have hl : ‖lam‖<1 := by simpa [Real.norm_eq_abs,abs_of_nonneg h0] using h1
  have hs0 := summable_geometric_of_norm_lt_one hl
  have hs1 := summable_pow_mul_geometric_of_norm_lt_one 1 hl
  have hs2 := summable_pow_mul_geometric_of_norm_lt_one 2 hl
  have hs := ((hs2.add (hs1.mul_left 2)).add hs0).mul_left (Real.sqrt (1-lam^2))
  convert! hs using 1
  funext k
  simp only [tmsvCoefficient,pow_one]
  ring

/-- Weighted absolute-value diagonals of the ACTUAL partial transpose are
summable. Ordinary trace-class membership alone was not used to infer this. -/
theorem tmsv_PT_weighted_absolute_moment {lam : ℝ} (h0 : 0≤lam) (h1 : lam<1) :
    Summable (fun p : ℕ × ℕ => (p.1+1:ℝ)^2*(p.2+1:ℝ)^2*
      (inner ℂ (ket p) (CFC.abs (schmidtPartialTranspose (tmsvCoefficient lam)) (ket p))).re) := by
  have hc := (tmsv_coefficient_sum h0 h1).summable
  have hcn := tmsv_coefficient_nonneg h0
  have hs := tmsv_weighted_schmidt_summable h0 h1
  have hp := summable_mul_of_summable_norm hs.norm hs.norm
  convert! hp using 1
  funext p
  rcases p with ⟨i,j⟩
  rw [schmidtPartialTranspose,weighted_permutation_abs _ _ (schmidt_product_summable _ hc)
    (fun p=>mul_nonneg (hcn p.1) (hcn p.2)),diagonal_operator_ket _ (schmidt_product_summable _ hc)
    (fun p=>mul_nonneg (hcn p.1) (hcn p.2))]
  simp only [inner_smul_right,ket_inner,ket_apply,ite_true,mul_one,Complex.ofReal_re]
  ring

/-- A literal antisymmetric two-ket eigenvector detects negativity of the
input PT. It is not a numerical/symplectic-eigenvalue proxy. -/
theorem schmidt_partial_transpose_antisymmetric (c : ℕ → ℝ)
    (hc : Summable c) (hn : ∀ k,0≤c k) (i j : ℕ) :
    schmidtPartialTranspose c (ket (i,j)-ket (j,i)) =
      (-(c i*c j):ℂ) • (ket (i,j)-ket (j,i)) := by
  rw [map_sub,schmidt_partial_transpose_ket c hc hn,schmidt_partial_transpose_ket c hc hn]
  rw [mul_comm (c j : ℂ) (c i : ℂ)]
  module


lemma schmidt_partial_transpose_diagonal (c : ℕ → ℝ) (hc : Summable c)
    (hn : ∀ k,0≤c k) (i j : ℕ) :
    inner ℂ (ket (i,j)) (schmidtPartialTranspose c (ket (i,j))) =
      ((if i=j then c i^2 else 0 : ℝ):ℂ) := by
  rw [schmidt_partial_transpose_ket c hc hn]
  simp only [inner_smul_right,ket_inner,ket_apply,Prod.mk.injEq]
  by_cases hij : i=j
  · simp [hij,pow_two]
  · simp [hij,Ne.symm hij]

/-- The source partial transpose is self-adjoint and still has trace one.
Summability of its diagonal is checked separately from the trace-norm tail. -/
theorem tmsv_PT_selfadjoint_trace {lam : ℝ} (h0 : 0≤lam) (h1 : lam<1) :
    IsSelfAdjoint (schmidtPartialTranspose (tmsvCoefficient lam)) ∧
    HasSum (fun p : ℕ × ℕ=>inner ℂ (ket p)
      (schmidtPartialTranspose (tmsvCoefficient lam) (ket p))) (1:ℂ) ∧
    fockTrace (schmidtPartialTranspose (tmsvCoefficient lam))=1 := by
  have hc := (tmsv_coefficient_sum h0 h1).summable
  have hn := tmsv_coefficient_nonneg h0
  have hs := Complex.ofRealCLM.hasSum
    (diagonal_pair_hasSum _ (tmsv_coefficient_square_sum h0 h1))
  have he : HasSum (fun p : ℕ × ℕ=>inner ℂ (ket p)
      (schmidtPartialTranspose (tmsvCoefficient lam) (ket p))) (1:ℂ) := by
    convert! hs using 1
    funext p
    exact schmidt_partial_transpose_diagonal _ hc hn p.1 p.2
  exact ⟨schmidt_partial_transpose_selfadjoint _ hc hn,he,he.tsum_eq⟩

/-- Nonpositive partial transpose is witnessed by an actual antisymmetric
finite-energy vector in the infinite Fock space. -/
theorem tmsv_PT_not_positive {lam : ℝ} (h0 : 0<lam) (h1 : lam<1) :
    ¬ 0≤schmidtPartialTranspose (tmsvCoefficient lam) := by
  intro hpos
  let c := tmsvCoefficient lam
  let v : FockSpace (ℕ × ℕ) := ket (0,1)-ket (1,0)
  have hc := (tmsv_coefficient_sum h0.le h1).summable
  have hn := tmsv_coefficient_nonneg h0.le
  have he := schmidt_partial_transpose_antisymmetric c hc hn 0 1
  have hv : inner ℂ v v = 2 := by
    dsimp [v]
    simp only [inner_sub_left,inner_sub_right,ket_inner,ket_apply]
    norm_num
  have htest := ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hpos).re_inner_nonneg_right v
  have heval : (inner ℂ v (schmidtPartialTranspose c v)).re = -2*(c 0*c 1) := by
    rw [he,inner_smul_right,hv]
    simp [Complex.mul_re]
    <;> ring
  change 0≤(inner ℂ v (schmidtPartialTranspose c v)).re at htest
  rw [heval] at htest
  have hsq : 0<1-lam^2 := by nlinarith
  have hprod : 0<c 0*c 1 := by
    dsimp [c,tmsvCoefficient]
    positivity
  linarith

end Inflation.Bosonic

import Inflation.Bosonic.TMSVMoments

/-! Actual ladder-operator domains and quadratic-form covariance of the SAME
infinite source TMSV vector. Sparse coordinate graphs are used for the
unbounded operators; no bounded annihilation operator or moment-continuity
under arbitrary channels is assumed. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal CStarAlgebra NonUnitalContinuousFunctionalCalculus

/-- An l1 ket series, used to construct vectors in actual l2, not just formal coefficients. -/
def ketSeries (a : ℕ → ℝ) (f : ℕ → ℕ × ℕ) : FockSpace (ℕ × ℕ) :=
  ∑' k,(a k : ℂ) • ket (f k)

lemma ket_series_summable (a : ℕ → ℝ) (ha : Summable a) (f : ℕ → ℕ × ℕ) :
    Summable (fun k=>(a k : ℂ) • ket (f k)) := by
  apply Summable.of_norm
  simpa only [norm_smul,ket_norm,mul_one,Complex.norm_real] using ha.norm

def lowerDiagonalVector (a : ℕ → ℝ) := ketSeries a (fun k=>(k,k+1))
def upperDiagonalVector (a : ℕ → ℝ) := ketSeries a (fun k=>(k+1,k))

lemma lower_diagonal_coefficient (a : ℕ → ℝ) (ha : Summable a) (i j : ℕ) :
    lowerDiagonalVector a (i,j)=if j=i+1 then (a i : ℂ) else 0 := by
  have hs := ket_series_summable a ha (fun k=>(k,k+1))
  have he := (lp.evalCLM ℂ (fun _ : ℕ × ℕ=>ℂ) 2 (i,j)).map_tsum hs
  change (lp.evalCLM ℂ (fun _ : ℕ × ℕ=>ℂ) 2 (i,j)) (∑' k,(a k : ℂ) • ket (k,k+1))=_
  rw [he]
  change (∑' k,((a k : ℂ) • ket (k,k+1)) (i,j))=_
  simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,ket_apply,Prod.mk.injEq]
  rw [tsum_eq_single i]
  · by_cases h : j=i+1 <;> simp [h,eq_comm]
  · intro k hk
    simp [hk]

lemma upper_diagonal_coefficient (a : ℕ → ℝ) (ha : Summable a) (i j : ℕ) :
    upperDiagonalVector a (i,j)=if i=j+1 then (a j : ℂ) else 0 := by
  have hs := ket_series_summable a ha (fun k=>(k+1,k))
  have he := (lp.evalCLM ℂ (fun _ : ℕ × ℕ=>ℂ) 2 (i,j)).map_tsum hs
  change (lp.evalCLM ℂ (fun _ : ℕ × ℕ=>ℂ) 2 (i,j)) (∑' k,(a k : ℂ) • ket (k+1,k))=_
  rw [he]
  change (∑' k,((a k : ℂ) • ket (k+1,k)) (i,j))=_
  simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,ket_apply,Prod.mk.injEq]
  rw [tsum_eq_single j]
  · by_cases h : i=j+1 <;> simp [h,eq_comm]
  · intro k hk
    simp [hk]

lemma lower_diagonal_inner_series (a b : ℕ → ℝ) (ha : Summable a) (hb : Summable b) :
    HasSum (fun k=>((a k*b k : ℝ):ℂ)) (inner ℂ (lowerDiagonalVector a) (lowerDiagonalVector b)) := by
  have hs := (innerSL ℂ (lowerDiagonalVector a)).hasSum
    (ket_series_summable b hb (fun k=>(k,k+1))).hasSum
  convert! hs using 1
  funext k
  simp [inner_smul_right,inner_ket,lower_diagonal_coefficient a ha,mul_comm]

lemma upper_diagonal_inner_series (a b : ℕ → ℝ) (ha : Summable a) (hb : Summable b) :
    HasSum (fun k=>((a k*b k : ℝ):ℂ)) (inner ℂ (upperDiagonalVector a) (upperDiagonalVector b)) := by
  have hs := (innerSL ℂ (upperDiagonalVector a)).hasSum
    (ket_series_summable b hb (fun k=>(k+1,k))).hasSum
  convert! hs using 1
  funext k
  simp [inner_smul_right,inner_ket,upper_diagonal_coefficient a ha,mul_comm]

lemma lower_upper_inner_zero (a b : ℕ → ℝ) (ha : Summable a) (hb : Summable b) :
    inner ℂ (lowerDiagonalVector a) (upperDiagonalVector b)=0 := by
  have hs := (innerSL ℂ (lowerDiagonalVector a)).hasSum
    (ket_series_summable b hb (fun k=>(k+1,k))).hasSum
  have he : ∀ k,innerSL ℂ (lowerDiagonalVector a) ((b k : ℂ) • ket (k+1,k))=0 := by
    intro k
    simp [inner_smul_right,inner_ket,lower_diagonal_coefficient a ha,
      show k≠k+1+1 by omega]
  have hzero := hs.tsum_eq.symm
  simp only [he,tsum_zero] at hzero
  exact hzero

lemma schmidt_lower_inner_zero (c a : ℕ → ℝ) (hc : Summable c) (hn : ∀ k,0≤c k)
    (ha : Summable a) : inner ℂ (schmidtVector c) (lowerDiagonalVector a)=0 := by
  have hs := (innerSL ℂ (schmidtVector c)).hasSum
    (ket_series_summable a ha (fun k=>(k,k+1))).hasSum
  have he : ∀ k,innerSL ℂ (schmidtVector c) ((a k : ℂ) • ket (k,k+1))=0 := by
    intro k
    simp [inner_smul_right,inner_ket,schmidt_vector_coefficient c hc hn]
  have hzero := hs.tsum_eq.symm
  simp only [he,tsum_zero] at hzero
  exact hzero

lemma schmidt_upper_inner_zero (c a : ℕ → ℝ) (hc : Summable c) (hn : ∀ k,0≤c k)
    (ha : Summable a) : inner ℂ (schmidtVector c) (upperDiagonalVector a)=0 := by
  have hs := (innerSL ℂ (schmidtVector c)).hasSum
    (ket_series_summable a ha (fun k=>(k+1,k))).hasSum
  have he : ∀ k,innerSL ℂ (schmidtVector c) ((a k : ℂ) • ket (k+1,k))=0 := by
    intro k
    simp [inner_smul_right,inner_ket,schmidt_vector_coefficient c hc hn]
  have hzero := hs.tsum_eq.symm
  simp only [he,tsum_zero] at hzero
  exact hzero

/-- Actual coefficients of creation/annihilation in the canonical Fock representation. -/
def annihilationCoefficient (side : Fin 2) (psi : FockSpace (ℕ × ℕ)) (p : ℕ × ℕ) : ℂ :=
  if side=0 then (Real.sqrt (p.1+1) : ℂ)*psi (p.1+1,p.2)
  else (Real.sqrt (p.2+1) : ℂ)*psi (p.1,p.2+1)

def creationCoefficient (side : Fin 2) (psi : FockSpace (ℕ × ℕ)) (p : ℕ × ℕ) : ℂ :=
  if side=0 then match p.1 with
    | 0=>0
    | k+1=>(Real.sqrt (k+1) : ℂ)*psi (k,p.2)
  else match p.2 with
    | 0=>0
    | k+1=>(Real.sqrt (k+1) : ℂ)*psi (p.1,k)

def HasAnnihilationImage (side : Fin 2) (psi image : FockSpace (ℕ × ℕ)) : Prop :=
  ∀ p,image p=annihilationCoefficient side psi p

def HasCreationImage (side : Fin 2) (psi image : FockSpace (ℕ × ℕ)) : Prop :=
  ∀ p,image p=creationCoefficient side psi p

/-- The domain graphs are single-valued whenever an l2 image exists. -/
theorem annihilation_image_unique (side : Fin 2) {psi u v : FockSpace (ℕ × ℕ)}
    (hu : HasAnnihilationImage side psi u) (hv : HasAnnihilationImage side psi v) : u=v := by
  apply lp.ext
  funext p
  exact (hu p).trans (hv p).symm

theorem creation_image_unique (side : Fin 2) {psi u v : FockSpace (ℕ × ℕ)}
    (hu : HasCreationImage side psi u) (hv : HasCreationImage side psi v) : u=v := by
  apply lp.ext
  funext p
  exact (hu p).trans (hv p).symm

def tmsvRaisingWeight (n : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (k+1)*tmsvCoefficient (tmsvParameter n) k

def sourceTMSVVector (n : ℝ) := schmidtVector (tmsvCoefficient (tmsvParameter n))
def tmsvLowerVector (n : ℝ) := lowerDiagonalVector (tmsvRaisingWeight n)
def tmsvUpperVector (n : ℝ) := upperDiagonalVector (tmsvRaisingWeight n)

lemma tmsv_raising_weight_nonneg {n : ℝ} (hn : 0<n) (k : ℕ) : 0≤tmsvRaisingWeight n k :=
  mul_nonneg (Real.sqrt_nonneg _) (tmsv_coefficient_nonneg (tmsv_parameter_range hn).1.le k)

lemma tmsv_raising_weight_summable {n : ℝ} (hn : 0<n) : Summable (tmsvRaisingWeight n) := by
  obtain ⟨h0,h1⟩ := tmsv_parameter_range hn
  apply Summable.of_nonneg_of_le (tmsv_raising_weight_nonneg hn) _ (tmsv_weighted_schmidt_summable h0.le h1)
  intro k
  have hk : 0≤(k:ℝ) := Nat.cast_nonneg k
  have hb : Real.sqrt (k+1)≤(k+1:ℝ)^2 := by
    have hh := Real.sq_sqrt (by positivity : 0≤(k+1:ℝ))
    have hroot := Real.sqrt_nonneg (k+1:ℝ)
    nlinarith [sq_nonneg (k:ℝ)]
  exact mul_le_mul_of_nonneg_right hb (tmsv_coefficient_nonneg h0.le k)

lemma tmsv_raising_square_sum {n : ℝ} (hn : 0<n) :
    HasSum (fun k=>tmsvRaisingWeight n k^2) (n+1) := by
  obtain ⟨h0,h1⟩ := tmsv_parameter_range hn
  have hs := (tmsv_source_number_expectation hn).add (tmsv_coefficient_square_sum h0.le h1)
  convert! hs using 1
  funext k
  rw [tmsvRaisingWeight,mul_pow,Real.sq_sqrt (by positivity : 0≤(k+1:ℝ))]
  ring

/-- The two actual shifted Hilbert vectors have squared norm n+1. -/
theorem tmsv_shifted_gram {n : ℝ} (hn : 0<n) :
    inner ℂ (tmsvLowerVector n) (tmsvLowerVector n)=(n+1 : ℂ) ∧
    inner ℂ (tmsvUpperVector n) (tmsvUpperVector n)=(n+1 : ℂ) ∧
    inner ℂ (tmsvLowerVector n) (tmsvUpperVector n)=0 ∧
    inner ℂ (tmsvUpperVector n) (tmsvLowerVector n)=0 := by
  have ha := tmsv_raising_weight_summable hn
  have hs := Complex.ofRealCLM.hasSum (tmsv_raising_square_sum hn)
  have hl := lower_diagonal_inner_series _ _ ha ha
  have hu := upper_diagonal_inner_series _ _ ha ha
  have hcross := lower_upper_inner_zero _ _ ha ha
  have hs0 : HasSum (fun k=>((tmsvRaisingWeight n k*tmsvRaisingWeight n k : ℝ):ℂ)) (n+1:ℂ) := by
    simpa [pow_two] using hs
  refine ⟨hl.unique hs0,hu.unique hs0,hcross,?_⟩
  change inner ℂ (upperDiagonalVector _) (lowerDiagonalVector _)=0
  rw [← inner_conj_symm,hcross]
  simp

lemma tmsv_coefficient_succ (lam : ℝ) (k : ℕ) :
    tmsvCoefficient lam (k+1)=lam*tmsvCoefficient lam k := by
  simp only [tmsvCoefficient,pow_succ]
  ring

/-- This scalar identity will be connected to an actual cross quadratic form. -/
lemma tmsv_parameter_cross {n : ℝ} (hn : 0<n) :
    tmsvParameter n*(n+1)=Real.sqrt (n*(n+1)) := by
  have hsq : tmsvParameter n^2=n/(n+1) := Real.sq_sqrt (by positivity)
  have hr : (tmsvParameter n*(n+1))^2=n*(n+1) := by
    rw [mul_pow,hsq]
    field_simp
    <;> ring
  have hp : 0≤tmsvParameter n*(n+1) := mul_nonneg (tmsv_parameter_range hn).1.le (by linarith)
  have hroot := Real.sq_sqrt (by positivity : 0≤n*(n+1))
  have hnonneg := Real.sqrt_nonneg (n*(n+1))
  nlinarith

/-- All four ladder images are actual l2 vectors of the source state. -/
theorem tmsv_ladder_domains {n : ℝ} (hn : 0<n) :
    HasAnnihilationImage 0 (sourceTMSVVector n) ((tmsvParameter n : ℂ) • tmsvLowerVector n) ∧
    HasCreationImage 0 (sourceTMSVVector n) (tmsvUpperVector n) ∧
    HasAnnihilationImage 1 (sourceTMSVVector n) ((tmsvParameter n : ℂ) • tmsvUpperVector n) ∧
    HasCreationImage 1 (sourceTMSVVector n) (tmsvLowerVector n) := by
  have ha := tmsv_raising_weight_summable hn
  have hc := (tmsv_coefficient_sum (tmsv_parameter_range hn).1.le (tmsv_parameter_range hn).2).summable
  have hp := tmsv_coefficient_nonneg (tmsv_parameter_range hn).1.le
  constructor
  · rintro ⟨i,j⟩
    simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,tmsvLowerVector,lower_diagonal_coefficient _ ha,
      annihilationCoefficient,ite_true,sourceTMSVVector,schmidt_vector_coefficient _ hc hp]
    by_cases hij : j=i+1 <;> simp [hij,eq_comm,tmsvRaisingWeight,tmsv_coefficient_succ] <;> ring
  constructor
  · rintro ⟨i,j⟩
    cases i with
    | zero => simp [creationCoefficient,tmsvUpperVector,upper_diagonal_coefficient _ ha]
    | succ i =>
      simp only [creationCoefficient,ite_true,tmsvUpperVector,upper_diagonal_coefficient _ ha,
        sourceTMSVVector,schmidt_vector_coefficient _ hc hp,Nat.succ_eq_add_one,Nat.add_right_cancel_iff]
      by_cases hij : i=j <;> simp [hij,tmsvRaisingWeight]
  constructor
  · rintro ⟨i,j⟩
    simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,tmsvUpperVector,upper_diagonal_coefficient _ ha,
      annihilationCoefficient,show (1:Fin 2)≠0 by decide,ite_false,sourceTMSVVector,schmidt_vector_coefficient _ hc hp]
    by_cases hij : i=j+1 <;> simp [hij,eq_comm,tmsvRaisingWeight,tmsv_coefficient_succ] <;> ring
  · rintro ⟨i,j⟩
    cases j with
    | zero => simp [creationCoefficient,tmsvLowerVector,lower_diagonal_coefficient _ ha]
    | succ j =>
      simp only [creationCoefficient,show (1:Fin 2)≠0 by decide,ite_false,tmsvLowerVector,
        lower_diagonal_coefficient _ ha,sourceTMSVVector,schmidt_vector_coefficient _ hc hp,
        Nat.succ_eq_add_one,Nat.add_right_cancel_iff]
      by_cases hij : i=j <;> simp [hij,eq_comm,tmsvRaisingWeight]


/-- The two local annihilation images, already proved to belong to l2. -/
def tmsvAnnihilationVector (n : ℝ) (side : Fin 2) : FockSpace (ℕ × ℕ) :=
  if side=0 then (tmsvParameter n : ℂ) • tmsvLowerVector n
  else (tmsvParameter n : ℂ) • tmsvUpperVector n

def tmsvCreationVector (n : ℝ) (side : Fin 2) : FockSpace (ℕ × ℕ) :=
  if side=0 then tmsvUpperVector n else tmsvLowerVector n

lemma tmsv_ladder_images {n : ℝ} (hn : 0<n) (side : Fin 2) :
    HasAnnihilationImage side (sourceTMSVVector n) (tmsvAnnihilationVector n side) ∧
    HasCreationImage side (sourceTMSVVector n) (tmsvCreationVector n side) := by
  have h := tmsv_ladder_domains hn
  fin_cases side
  · exact ⟨h.1,h.2.1⟩
  · exact ⟨h.2.2.1,h.2.2.2⟩

def quadratureCoefficient (i : Fin 2 × Fin 2) (psi : FockSpace (ℕ × ℕ))
    (p : ℕ × ℕ) : ℂ :=
  if i.2=0 then ((Real.sqrt 2/2 : ℝ):ℂ)*
    (annihilationCoefficient i.1 psi p+creationCoefficient i.1 psi p)
  else (Complex.I*((Real.sqrt 2/2 : ℝ):ℂ))*
    (creationCoefficient i.1 psi p-annihilationCoefficient i.1 psi p)

def HasQuadratureImage (i : Fin 2 × Fin 2) (psi image : FockSpace (ℕ × ℕ)) : Prop :=
  ∀ p,image p=quadratureCoefficient i psi p

/-- q=(a+a†)/sqrt(2), p=i(a†-a)/sqrt(2), in mode-first order. -/
def tmsvQuadratureVector (n : ℝ) (i : Fin 2 × Fin 2) : FockSpace (ℕ × ℕ) :=
  if i.2=0 then ((Real.sqrt 2/2 : ℝ):ℂ) •
    (tmsvAnnihilationVector n i.1+tmsvCreationVector n i.1)
  else (Complex.I*((Real.sqrt 2/2 : ℝ):ℂ)) •
    (tmsvCreationVector n i.1-tmsvAnnihilationVector n i.1)

/-- Actual unbounded quadratures have these l2 images on the source state. -/
theorem tmsv_quadrature_domains {n : ℝ} (hn : 0<n) (i : Fin 2 × Fin 2) :
    HasQuadratureImage i (sourceTMSVVector n) (tmsvQuadratureVector n i) := by
  intro p
  have h := tmsv_ladder_images hn i.1
  unfold tmsvQuadratureVector quadratureCoefficient
  split_ifs <;> simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,lp.coeFn_add,
    Pi.add_apply,lp.coeFn_sub,Pi.sub_apply,h.1 p,h.2 p]


def tmsvQuadratureWeights (n : ℝ) (i : Fin 2 × Fin 2) : ℂ × ℂ :=
  let s : ℂ := ((Real.sqrt 2/2 : ℝ):ℂ)
  let lam : ℂ := tmsvParameter n
  if i.1=0 then
    if i.2=0 then (s*lam,s) else (-Complex.I*s*lam,Complex.I*s)
  else if i.2=0 then (s,s*lam) else (Complex.I*s,-Complex.I*s*lam)

lemma tmsv_quadrature_linear_combination (n : ℝ) (i : Fin 2 × Fin 2) :
    tmsvQuadratureVector n i=(tmsvQuadratureWeights n i).1 • tmsvLowerVector n+
      (tmsvQuadratureWeights n i).2 • tmsvUpperVector n := by
  rcases i with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp only [tmsvQuadratureVector,tmsvAnnihilationVector,tmsvCreationVector,tmsvQuadratureWeights,
      Prod.fst,Prod.snd,ite_true,ite_false,Fin.zero_eta,Fin.isValue,Fin.reduceFinMk,show (1:Fin 2)≠0 by decide] <;> module

lemma tmsv_two_vector_gram {n : ℝ} (hn : 0<n) (a b c d : ℂ) :
    inner ℂ (a • tmsvLowerVector n+b • tmsvUpperVector n)
      (c • tmsvLowerVector n+d • tmsvUpperVector n)=
      (star a*c+star b*d)*(n+1:ℂ) := by
  have h := tmsv_shifted_gram hn
  simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    h.1,h.2.1,h.2.2.1,h.2.2.2,mul_zero,add_zero,zero_add,Complex.star_def]
  ring

/-- Zero first moments are checked on the actual vectors, not assigned. -/
theorem tmsv_quadrature_mean_zero {n : ℝ} (hn : 0<n) (i : Fin 2 × Fin 2) :
    inner ℂ (sourceTMSVVector n) (tmsvQuadratureVector n i)=0 := by
  have ha := tmsv_raising_weight_summable hn
  have hc := (tmsv_coefficient_sum (tmsv_parameter_range hn).1.le (tmsv_parameter_range hn).2).summable
  have hp := tmsv_coefficient_nonneg (tmsv_parameter_range hn).1.le
  have hL : inner ℂ (sourceTMSVVector n) (tmsvLowerVector n)=0 := schmidt_lower_inner_zero _ _ hc hp ha
  have hU : inner ℂ (sourceTMSVVector n) (tmsvUpperVector n)=0 := schmidt_upper_inner_zero _ _ hc hp ha
  rw [tmsv_quadrature_linear_combination]
  simp only [inner_add_right,inner_smul_right,hL,hU,mul_zero,add_zero]

/-- The missing cross second moment is an actual ladder quadratic form. -/
theorem source_tmsv_cross_moment {n : ℝ} (hn : 0<n) :
    inner ℂ (tmsvCreationVector n 0) (tmsvAnnihilationVector n 1)=
      ((Real.sqrt (n*(n+1)) : ℝ):ℂ) := by
  have h := tmsv_shifted_gram hn
  change inner ℂ (tmsvUpperVector n) ((tmsvParameter n : ℂ) • tmsvUpperVector n)=_
  rw [inner_smul_right,h.2.1]
  exact_mod_cast tmsv_parameter_cross hn

/-- Literal absolutely convergent Schmidt cross-moment series. -/
theorem source_tmsv_cross_moment_series {n : ℝ} (hn : 0<n) :
    HasSum (fun k : ℕ=>(k+1:ℝ)*tmsvCoefficient (tmsvParameter n) k*
      tmsvCoefficient (tmsvParameter n) (k+1)) (Real.sqrt (n*(n+1))) := by
  have hs := (tmsv_raising_square_sum hn).mul_left (tmsvParameter n)
  rw [tmsv_parameter_cross hn] at hs
  convert! hs using 1
  funext k
  rw [tmsv_coefficient_succ,tmsvRaisingWeight,mul_pow,Real.sq_sqrt (by positivity : 0≤(k+1:ℝ))]
  ring

/-- Real covariance of the actual quadrature images. This is computed from
Hilbert inner products and agrees with the source finite matrix below. -/
def tmsvActualCovariance (n : ℝ) : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℝ :=
  fun i j=>(inner ℂ (tmsvQuadratureVector n i) (tmsvQuadratureVector n j)).re

/-- All sixteen quadratic-form entries, including the sign of p-p correlation. -/
theorem tmsv_actual_covariance_entries {n : ℝ} (hn : 0<n)
    (i j : Fin 2 × Fin 2) :
    tmsvActualCovariance n i j=
      if i.1=j.1 then (if i.2=j.2 then n+1/2 else 0)
      else (if i.2=j.2 then (if i.2=0 then Real.sqrt (n*(n+1)) else -Real.sqrt (n*(n+1))) else 0) := by
  have h := tmsv_shifted_gram hn
  have hs : Real.sqrt 2^2=2 := Real.sq_sqrt (by norm_num)
  have hl : tmsvParameter n^2*(n+1)=n := by
    rw [show tmsvParameter n^2=n/(n+1) from Real.sq_sqrt (by positivity)]
    field_simp
  have hc := tmsv_parameter_cross hn
  ring_nf at hl hc
  unfold tmsvActualCovariance
  rw [tmsv_quadrature_linear_combination,tmsv_quadrature_linear_combination,tmsv_two_vector_gram hn]
  rcases i with ⟨i,a⟩
  rcases j with ⟨j,b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp [tmsvQuadratureWeights,Complex.star_def,Complex.mul_re,Complex.mul_im] <;>
    ring_nf <;> rw [hs] <;> nlinarith [hl,hc]

/-- Density-operator semantics of a pure finite-quadratic-form covariance.
The vectors are actual domain witnesses, and rho is the same rank-one operator. -/
def HasPureFockCovariance (rho : FockOperator (ℕ × ℕ))
    (V : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℝ) : Prop :=
  ∃ psi : FockSpace (ℕ × ℕ), ∃ R : (Fin 2 × Fin 2) → FockSpace (ℕ × ℕ),
    rho=rankOne ℂ psi psi ∧ ‖psi‖=1 ∧
    (∀ i,HasQuadratureImage i psi (R i)) ∧ (∀ i,inner ℂ psi (R i)=0) ∧
    (∀ i j,V i j=(inner ℂ (R i) (R j)).re)

/-- The covariance is attached to the SAME source density operator. No
unproved arbitrary Gaussian-channel moment preservation is used. -/
theorem source_tmsv_actual_covariance {n : ℝ} (hn : 0<n) :
    HasPureFockCovariance (sourceTMSV n hn).operator (tmsvActualCovariance n) := by
  refine ⟨sourceTMSVVector n,tmsvQuadratureVector n,rfl,?_,tmsv_quadrature_domains hn,
    tmsv_quadrature_mean_zero hn,fun _ _=>rfl⟩
  exact (tmsv_state_normalized (tmsv_parameter_range hn).1.le (tmsv_parameter_range hn).2).1

end Inflation.Bosonic

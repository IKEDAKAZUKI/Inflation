import Inflation.Bosonic.PolarFactor

/-! Hilbert--Schmidt estimates for actual (possibly rectangular) Fock maps.
The column Hilbert sum retains the summability domain explicitly. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal CStarAlgebra NonUnitalContinuousFunctionalCalculus

def IsFockHilbertSchmidt {ι κ : Type*} (A : FockSpace ι →L[ℂ] FockSpace κ) : Prop :=
  Summable (fun i=>‖A (ket i)‖^2)

def fockHSSquare {ι κ : Type*} (A : FockSpace ι →L[ℂ] FockSpace κ) : ℝ :=
  ∑' i,‖A (ket i)‖^2

def fockHSNorm {ι κ : Type*} (A : FockSpace ι →L[ℂ] FockSpace κ) : ℝ :=
  Real.sqrt (fockHSSquare A)

def hsColumns {ι κ : Type*} (A : FockSpace ι →L[ℂ] FockSpace κ)
    (hA : IsFockHilbertSchmidt A) : lp (fun _ : ι=>FockSpace κ) 2 :=
  ⟨fun i=>A (ket i),memℓp_gen (by simpa only [IsFockHilbertSchmidt,ENNReal.toReal_ofNat,Real.rpow_two] using hA)⟩

lemma hs_square_nonneg {ι κ : Type*} (A : FockSpace ι →L[ℂ] FockSpace κ) :
    0≤fockHSSquare A := tsum_nonneg (fun i=>sq_nonneg _)

lemma hs_norm_nonneg {ι κ : Type*} (A : FockSpace ι →L[ℂ] FockSpace κ) :
    0≤fockHSNorm A := Real.sqrt_nonneg _

lemma hs_norm_sq {ι κ : Type*} (A : FockSpace ι →L[ℂ] FockSpace κ) :
    fockHSNorm A^2=fockHSSquare A := Real.sq_sqrt (hs_square_nonneg A)

lemma hs_columns_norm {ι κ : Type*} (A : FockSpace ι →L[ℂ] FockSpace κ)
    (hA : IsFockHilbertSchmidt A) : ‖hsColumns A hA‖=fockHSNorm A := by
  have hh : ‖hsColumns A hA‖^2=fockHSSquare A := by
    simpa only [hsColumns,fockHSSquare,ENNReal.toReal_ofNat,Real.rpow_two] using
      lp.norm_rpow_eq_tsum (by norm_num : 0<(2:ℝ≥0∞).toReal) (hsColumns A hA)
  nlinarith [hs_norm_sq A,hs_norm_nonneg A,norm_nonneg (hsColumns A hA)]

lemma hs_inner_summable {ι κ : Type*} (A B : FockSpace ι →L[ℂ] FockSpace κ)
    (hA : IsFockHilbertSchmidt A) (hB : IsFockHilbertSchmidt B) :
    Summable (fun i=>inner ℂ (A (ket i)) (B (ket i))) :=
  lp.summable_inner (hsColumns A hA) (hsColumns B hB)

lemma hs_inner_bound {ι κ : Type*} (A B : FockSpace ι →L[ℂ] FockSpace κ)
    (hA : IsFockHilbertSchmidt A) (hB : IsFockHilbertSchmidt B) :
    ‖∑' i,inner ℂ (A (ket i)) (B (ket i))‖≤fockHSNorm A*fockHSNorm B := by
  have h := norm_inner_le_norm (𝕜:=ℂ) (hsColumns A hA) (hsColumns B hB)
  rw [hs_columns_norm,hs_columns_norm] at h
  exact h

lemma hs_left_ideal {ι κ η : Type*} (B : FockSpace κ →L[ℂ] FockSpace η)
    (A : FockSpace ι →L[ℂ] FockSpace κ) (hA : IsFockHilbertSchmidt A) :
    IsFockHilbertSchmidt (B.comp A) ∧ fockHSNorm (B.comp A)≤‖B‖*fockHSNorm A := by
  have hp : ∀ i,‖B (A (ket i))‖^2≤‖B‖^2*‖A (ket i)‖^2 := by
    intro i
    calc
      _ ≤ (‖B‖*‖A (ket i)‖)^2 := by gcongr;exact B.le_opNorm _
      _ = _ := mul_pow _ _ _
  have hs : Summable (fun i=>‖B (A (ket i))‖^2) :=
    (hA.mul_left (‖B‖^2)).of_nonneg_of_le (fun i=>sq_nonneg _) hp
  refine ⟨hs,?_⟩
  have hsum := hs.tsum_le_tsum hp (hA.mul_left (‖B‖^2))
  rw [hA.tsum_mul_left] at hsum
  change fockHSSquare (B.comp A)≤‖B‖^2*fockHSSquare A at hsum
  nlinarith [hs_norm_sq (B.comp A),hs_norm_sq A,hs_norm_nonneg (B.comp A),
    mul_nonneg (norm_nonneg B) (hs_norm_nonneg A)]

/-- Parseval on both Fock bases, before assuming either double sum finite. -/
lemma hs_extended_adjoint {ι κ : Type*} (A : FockSpace ι →L[ℂ] FockSpace κ) :
    (∑' j,ENNReal.ofReal (‖A.adjoint (ket j)‖^2))=
      ∑' i,ENNReal.ofReal (‖A (ket i)‖^2) := by
  have he : ∀ i j,‖inner ℂ (ket i) (A.adjoint (ket j))‖=
      ‖inner ℂ (ket j) (A (ket i))‖ := by
    intro i j
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact norm_inner_symm _ _
  calc
    _ = ∑' j,∑' i,ENNReal.ofReal (‖inner ℂ (ket i) (A.adjoint (ket j))‖^2) :=
      tsum_congr (fun j=>(hilbert_basis_extended_parseval (fockBasis ι) (A.adjoint (ket j))).symm)
    _ = ∑' i,∑' j,ENNReal.ofReal (‖inner ℂ (ket j) (A (ket i))‖^2) := by
      rw [ENNReal.tsum_comm]
      simp only [he]
    _ = _ := tsum_congr (fun i=>hilbert_basis_extended_parseval (fockBasis κ) (A (ket i)))

lemma hs_adjoint {ι κ : Type*} (A : FockSpace ι →L[ℂ] FockSpace κ)
    (hA : IsFockHilbertSchmidt A) :
    IsFockHilbertSchmidt A.adjoint ∧ fockHSNorm A.adjoint=fockHSNorm A := by
  have he := hs_extended_adjoint A
  have hf : (∑' j,ENNReal.ofReal (‖A.adjoint (ket j)‖^2))≠∞ := by
    rw [he]
    exact hA.tsum_ofReal_ne_top
  have hs := (nonnegative_tsum_finite_iff _ (fun i=>sq_nonneg _)).mp hf
  refine ⟨hs,?_⟩
  have heq : fockHSSquare A.adjoint=fockHSSquare A := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i=>sq_nonneg _) hs,
      ← ENNReal.ofReal_tsum_of_nonneg (fun i=>sq_nonneg _) hA] at he
    have hh := congrArg ENNReal.toReal he
    change (ENNReal.ofReal (fockHSSquare A.adjoint)).toReal=(ENNReal.ofReal (fockHSSquare A)).toReal at hh
    simpa only [ENNReal.toReal_ofReal (hs_square_nonneg _)] using hh
  exact congrArg Real.sqrt heq

lemma hs_right_ideal {ι κ η : Type*} (A : FockSpace κ →L[ℂ] FockSpace η)
    (B : FockSpace ι →L[ℂ] FockSpace κ) (hA : IsFockHilbertSchmidt A) :
    IsFockHilbertSchmidt (A.comp B) ∧ fockHSNorm (A.comp B)≤fockHSNorm A*‖B‖ := by
  have ha := hs_adjoint A hA
  have hb := hs_left_ideal B.adjoint A.adjoint ha.1
  have hc := hs_adjoint (B.adjoint.comp A.adjoint) hb.1
  simp only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint] at hc
  refine ⟨hc.1,?_⟩
  rw [hc.2]
  simpa only [ha.2,ContinuousLinearMap.adjoint.norm_map,mul_comm] using hb.2

lemma hs_add {ι κ : Type*} (A B : FockSpace ι →L[ℂ] FockSpace κ)
    (hA : IsFockHilbertSchmidt A) (hB : IsFockHilbertSchmidt B) :
    IsFockHilbertSchmidt (A+B) ∧ fockHSNorm (A+B)≤fockHSNorm A+fockHSNorm B := by
  have hmem := lp.memℓp (hsColumns A hA+hsColumns B hB)
  have hs : IsFockHilbertSchmidt (A+B) := by
    simpa only [IsFockHilbertSchmidt,ContinuousLinearMap.add_apply,lp.coeFn_add,
      Pi.add_apply,hsColumns,ENNReal.toReal_ofNat,Real.rpow_two] using
      hmem.summable (by norm_num : 0<(2:ℝ≥0∞).toReal)
  have he : hsColumns (A+B) hs=hsColumns A hA+hsColumns B hB := by
    apply lp.ext;funext i;rfl
  refine ⟨hs,?_⟩
  rw [← hs_columns_norm (A+B) hs,he]
  simpa only [hs_columns_norm] using norm_add_le (hsColumns A hA) (hsColumns B hB)

lemma hs_smul {ι κ : Type*} (z : ℂ) (A : FockSpace ι →L[ℂ] FockSpace κ)
    (hA : IsFockHilbertSchmidt A) : IsFockHilbertSchmidt (z • A) := by
  simpa only [IsFockHilbertSchmidt,ContinuousLinearMap.smul_apply,norm_smul,mul_pow] using
    hA.mul_left (‖z‖^2)

lemma hs_sub {ι κ : Type*} (A B : FockSpace ι →L[ℂ] FockSpace κ)
    (hA : IsFockHilbertSchmidt A) (hB : IsFockHilbertSchmidt B) :
    IsFockHilbertSchmidt (A-B) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using (hs_add A ((-1:ℂ) • B) hA (hs_smul (-1) B hB)).1

lemma sqrt_abs_hs {ι : Type*} (T : FockOperator ι) (ht : IsFockTraceClass T) :
    IsFockHilbertSchmidt (CFC.sqrt (CFC.abs T)) ∧
    fockHSNorm (CFC.sqrt (CFC.abs T))^2=fockTraceNorm T := by
  have he : ∀ i,‖CFC.sqrt (CFC.abs T) (ket i)‖^2=
      (inner ℂ (ket i) (CFC.abs T (ket i))).re := by
    intro i
    rw [positive_inner_sqrt _ (CFC.abs_nonneg T),Complex.ofReal_re]
  refine ⟨by simpa only [IsFockHilbertSchmidt,IsFockTraceClass,he] using ht,?_⟩
  rw [hs_norm_sq]
  simp only [fockHSSquare,fockTraceNorm,he]

/-- Every trace-class operator factors through two actual Hilbert--Schmidt
operators with factor norm product bounded by its existing CFC trace norm. -/
theorem trace_class_hs_factorization {ι : Type*} (T : FockOperator ι)
    (ht : IsFockTraceClass T) :
    ∃ P Q : FockOperator ι,IsFockHilbertSchmidt P ∧ IsFockHilbertSchmidt Q ∧
      T=P.adjoint*Q ∧ fockHSNorm P*fockHSNorm Q≤fockTraceNorm T := by
  obtain ⟨U,hU,hT,habs⟩ := exists_fock_polar_contraction T
  let R := CFC.sqrt (CFC.abs T)
  have hr := sqrt_abs_hs T ht
  have hUR := hs_left_ideal U R hr.1
  have hP := hs_adjoint (U.comp R) hUR.1
  refine ⟨(U.comp R).adjoint,R,hP.1,hr.1,?_,?_⟩
  · rw [ContinuousLinearMap.adjoint_adjoint]
    change T=(U*R)*R
    rw [mul_assoc,CFC.sqrt_mul_sqrt_self _ (CFC.abs_nonneg T)]
    exact hT
  · rw [hP.2]
    have hle : fockHSNorm (U.comp R)≤fockHSNorm R :=
      hUR.2.trans (by nlinarith [hs_norm_nonneg R])
    have hb := mul_le_mul_of_nonneg_right hle (hs_norm_nonneg R)
    have hr2 : fockHSNorm R^2=fockTraceNorm T := hr.2
    simpa only [← sq,hr2] using hb

end Inflation.Bosonic

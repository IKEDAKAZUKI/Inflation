import Mukanov.QSI.CrossCovariance

namespace Mukanov
open scoped MatrixOrder Matrix.Norms.L2Operator

abbrev BuresJointIndex := Quad ⊕ Quad

/-- All four original joint coordinates are retained in the Gram factor. -/
def buresWedge (U : Matrix Quad BuresJointIndex ℝ) (p : BuresJointIndex × BuresJointIndex) : ℝ :=
  U 0 p.1*U 1 p.2-U 0 p.2*U 1 p.1

/-- Finite Cauchy--Binet in the source two-coordinate case. -/
lemma bures_wedge_cross (U V : Matrix Quad BuresJointIndex ℝ) :
    (∑ p, buresWedge U p*buresWedge V p) = 2*Matrix.det (U*Matrix.transpose V) := by
  simp [buresWedge,Matrix.det_fin_two,Matrix.mul_apply,Matrix.transpose_apply,
    Fintype.sum_prod_type,Fintype.sum_sum_type,Fin.sum_univ_two]
  ring

lemma bures_wedge_sq (U : Matrix Quad BuresJointIndex ℝ) :
    (∑ p, buresWedge U p^2) = 2*Matrix.det (U*Matrix.transpose U) := by
  simpa only [pow_two] using bures_wedge_cross U U

/-- Determinant Cauchy--Schwarz is valid for singular Gram matrices. -/
lemma bures_gram_det_bound (U V : Matrix Quad BuresJointIndex ℝ) :
    Matrix.det (U*Matrix.transpose V)^2 ≤
      Matrix.det (U*Matrix.transpose U)*Matrix.det (V*Matrix.transpose V) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (buresWedge U) (buresWedge V)
  simp only [bures_wedge_cross,bures_wedge_sq] at h
  nlinarith

def buresSkewPair (U V : Matrix Quad BuresJointIndex ℝ)
    (p : BuresJointIndex × BuresJointIndex) : ℝ :=
  (U 0 p.1*V 0 p.2+U 1 p.1*V 1 p.2)-(U 0 p.2*V 0 p.1+U 1 p.2*V 1 p.1)

/-- Trace positivity as a finite sum of squares, with no inverse matrix. -/
lemma bures_skew_trace_identity (U V : Matrix Quad BuresJointIndex ℝ) :
    (∑ p, buresSkewPair U V p^2) =
      2*(Matrix.trace ((U*Matrix.transpose U)*(V*Matrix.transpose V))-
        Matrix.trace ((U*Matrix.transpose V)*(U*Matrix.transpose V))) := by
  simp [buresSkewPair,Matrix.trace,Matrix.mul_apply,Matrix.transpose_apply,
    Fintype.sum_prod_type,Fintype.sum_sum_type,Fin.sum_univ_two]
  ring

lemma bures_trace_square_identity (K : Mat2) :
    Matrix.trace K^2 = Matrix.trace (K*K)+2*Matrix.det K := by
  simp [Matrix.trace,Matrix.mul_apply,Matrix.det_fin_two,Fin.sum_univ_two]
  ring

lemma bures_gram_trace_bound (U V : Matrix Quad BuresJointIndex ℝ) :
    Matrix.trace (U*Matrix.transpose V)^2 ≤
      Matrix.trace ((U*Matrix.transpose U)*(V*Matrix.transpose V))+
        2*Matrix.det (U*Matrix.transpose V) := by
  have h : 0 ≤ ∑ p, buresSkewPair U V p^2 :=
    Finset.sum_nonneg (fun p _ => sq_nonneg _)
  rw [bures_skew_trace_identity] at h
  rw [bures_trace_square_identity]
  linarith

lemma matrix_select_gram {κ ι : Type*} [Fintype κ]
    (A : Matrix κ κ ℝ) (left right : ι → κ) :
    (A*Matrix.transpose A).submatrix left right =
      A.submatrix left id * Matrix.transpose (A.submatrix right id) := by
  ext i j
  simp [Matrix.mul_apply,Matrix.submatrix_apply,Matrix.transpose_apply]

/-- Every feasible block covariance has actual finite Gram factors. This
uses the PSD square root, not a positive-definiteness assumption. -/
theorem bures_block_gram_factor {C D K : Mat2} (h : GaussianBlockFeasible C D K) :
    ∃ U V : Matrix Quad BuresJointIndex ℝ,
      U*Matrix.transpose U=C ∧ V*Matrix.transpose V=D ∧ U*Matrix.transpose V=K := by
  let G : Matrix BuresJointIndex BuresJointIndex ℝ := Matrix.fromBlocks C K (Matrix.transpose K) D
  let A := CFC.sqrt G
  have hG : G.PosSemidef := h
  have hA : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)
  have hs : Matrix.transpose A=A := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hg : A*Matrix.transpose A=G := by
    rw [hs]
    exact CFC.sqrt_mul_sqrt_self G hG.nonneg
  refine ⟨A.submatrix Sum.inl id,A.submatrix Sum.inr id,?_,?_,?_⟩
  · rw [← matrix_select_gram,hg]
    rfl
  · rw [← matrix_select_gram,hg]
    rfl
  · rw [← matrix_select_gram,hg]
    rfl

noncomputable def buresFidelity2 (C D : Mat2) : ℝ :=
  Real.sqrt (Matrix.trace (C*D)+2*Real.sqrt (Matrix.det C*Matrix.det D))

/-- Upper value of the source 2x2 covariance optimization. Its proof covers
all singular PSD blocks, with no epsilon perturbation of marginal measures. -/
theorem bures_cross_trace_le {C D K : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef)
    (h : GaussianBlockFeasible C D K) : Matrix.trace K ≤ buresFidelity2 C D := by
  obtain ⟨U,V,hU,hV,hK⟩ := bures_block_gram_factor h
  have hd := bures_gram_det_bound U V
  have ht := bures_gram_trace_bound U V
  rw [hU,hV,hK] at hd ht
  have hdn := mul_nonneg hC.det_nonneg hD.det_nonneg
  have hds := Real.sq_sqrt hdn
  have hdk : Matrix.det K ≤ Real.sqrt (Matrix.det C*Matrix.det D) := by
    nlinarith [Real.sqrt_nonneg (Matrix.det C*Matrix.det D)]
  have hu : Matrix.trace K^2 ≤ Matrix.trace (C*D)+2*Real.sqrt (Matrix.det C*Matrix.det D) := by
    linarith
  have hn : 0 ≤ Matrix.trace (C*D)+2*Real.sqrt (Matrix.det C*Matrix.det D) :=
    (sq_nonneg (Matrix.trace K)).trans hu
  have hs := Real.sq_sqrt hn
  unfold buresFidelity2
  nlinarith [Real.sqrt_nonneg (Matrix.trace (C*D)+2*Real.sqrt (Matrix.det C*Matrix.det D))]

/-- Generic row-stacked Gram matrices give feasible Gaussian covariances. -/
lemma gaussianBlockFeasible_gram {κ : Type*} [Fintype κ]
    (A B : Matrix Quad κ ℝ) :
    GaussianBlockFeasible (A*Matrix.transpose A) (B*Matrix.transpose B) (A*Matrix.transpose B) := by
  have h := Matrix.posSemidef_self_mul_conjTranspose (Matrix.fromRows A B)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_fromRows,
    Matrix.fromRows_mul_fromCols,Matrix.transpose_mul,Matrix.transpose_transpose,GaussianBlockFeasible] using h

end Mukanov

namespace Mukanov
open scoped MatrixOrder Matrix.Norms.L2Operator

/-- Trace of the positive square root of a 2x2 PSD matrix. -/
theorem bures_sqrt_trace_two {H : Mat2} (hH : H.PosSemidef) :
    Matrix.trace (CFC.sqrt H) = Real.sqrt (Matrix.trace H+2*Real.sqrt (Matrix.det H)) := by
  let R := CFC.sqrt H
  have hR : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)
  have hRR : R*R=H := CFC.sqrt_mul_sqrt_self H hH.nonneg
  have hd : Matrix.det H=Matrix.det R^2 := by
    rw [← hRR,Matrix.det_mul,pow_two]
  have hdr : Real.sqrt (Matrix.det H)=Matrix.det R := by
    rw [hd,Real.sqrt_sq hR.det_nonneg]
  have ht := bures_trace_square_identity R
  rw [hRR] at ht
  change Matrix.trace R = _
  rw [hdr,← ht,Real.sqrt_sq hR.trace_nonneg]

/-- The square root is applied to the symmetric PSD sandwich, never to CD. -/
theorem bures_fidelity_trace_sqrt {C D : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    buresFidelity2 C D = Matrix.trace (CFC.sqrt (CFC.sqrt D*C*CFC.sqrt D)) := by
  let B := CFC.sqrt D
  have hB : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)
  have hBB : B*B=D := CFC.sqrt_mul_sqrt_self D hD.nonneg
  have hBt : Matrix.transpose B=B := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.isHermitian.eq
  have hH : (B*C*B).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,hBt] using
      hC.mul_mul_conjTranspose_same B
  have ht : Matrix.trace (B*C*B)=Matrix.trace (C*D) := by
    rw [Matrix.trace_mul_cycle,hBB,Matrix.trace_mul_comm]
  have hd : Matrix.det (B*C*B)=Matrix.det C*Matrix.det D := by
    rw [← hBB,Matrix.det_mul,Matrix.det_mul,Matrix.det_mul]
    ring
  rw [bures_sqrt_trace_two hH,ht,hd]
  rfl

lemma bures_polar_scalar_identity {A B : Mat2} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    Matrix.trace (B*A)^2 + ((B*A) 0 1-(B*A) 1 0)^2 =
      Matrix.trace ((A*A)*(B*B))+2*Matrix.det A*Matrix.det B := by
  have ha := (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).apply 0 1
  have hb := (Matrix.isHermitian_iff_isSymm.mp hB.isHermitian).apply 0 1
  simp [Matrix.trace,Matrix.mul_apply,Matrix.det_fin_two,Fin.sum_univ_two,ha,hb]
  ring

noncomputable def buresRotation (x y t : ℝ) : Mat2 := Mat2.ofEntries (x/t) (-y/t) (y/t) (x/t)

lemma buresRotation_orthogonal {x y t : ℝ} (ht : t ≠ 0) (hs : t^2=x^2+y^2) :
    Matrix.transpose (buresRotation x y t)*buresRotation x y t=1 ∧
      buresRotation x y t*Matrix.transpose (buresRotation x y t)=1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [buresRotation,Mat2.ofEntries,Matrix.mul_apply,Matrix.transpose_apply,
      Matrix.vecMul,dotProduct,Fin.sum_univ_two] <;> field_simp [ht] <;> nlinarith [hs]

lemma buresRotation_trace (M : Mat2) {t : ℝ} (ht : t ≠ 0)
    (hs : t^2=Matrix.trace M^2+(M 0 1-M 1 0)^2) :
    Matrix.trace (M*buresRotation (Matrix.trace M) (M 0 1-M 1 0) t)=t := by
  simp [Matrix.trace,Fin.sum_univ_two] at hs
  simp [buresRotation,Mat2.ofEntries,Matrix.trace,Matrix.mul_apply,Matrix.vecMul,
    dotProduct,Fin.sum_univ_two]
  field_simp [ht]
  nlinarith [hs]

/-- An optimal cross covariance is attained even when C or D is singular.
A two-dimensional polar rotation supplies it without regularizing the laws. -/
theorem bures_cross_trace_attained {C D : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    ∃ K : Mat2, GaussianBlockFeasible C D K ∧ Matrix.trace K=buresFidelity2 C D := by
  let A := CFC.sqrt C
  let B := CFC.sqrt D
  have hA : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)
  have hB : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)
  have hAA : A*A=C := CFC.sqrt_mul_sqrt_self C hC.nonneg
  have hBB : B*B=D := CFC.sqrt_mul_sqrt_self D hD.nonneg
  have hAt : Matrix.transpose A=A := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hBt : Matrix.transpose B=B := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.isHermitian.eq
  have hdC : Matrix.det C=Matrix.det A^2 := by rw [← hAA,Matrix.det_mul,pow_two]
  have hdD : Matrix.det D=Matrix.det B^2 := by rw [← hBB,Matrix.det_mul,pow_two]
  have hd : Real.sqrt (Matrix.det C*Matrix.det D)=Matrix.det A*Matrix.det B := by
    rw [hdC,hdD,← mul_pow,Real.sqrt_sq (mul_nonneg hA.det_nonneg hB.det_nonneg)]
  let x := Matrix.trace (B*A)
  let y := (B*A) 0 1-(B*A) 1 0
  let t := Real.sqrt (x^2+y^2)
  have hts : t^2=x^2+y^2 := Real.sq_sqrt (by positivity)
  have hscalar : x^2+y^2=Matrix.trace (C*D)+2*Real.sqrt (Matrix.det C*Matrix.det D) := by
    have h := bures_polar_scalar_identity hA hB
    rw [hAA,hBB] at h
    rw [hd]
    simpa only [mul_assoc] using h
  have htf : t=buresFidelity2 C D := by
    change Real.sqrt (x^2+y^2)=_
    rw [hscalar]
    rfl
  have hTop : A*Matrix.transpose A=C := by rw [hAt,hAA]
  have hBottom : B*Matrix.transpose B=D := by rw [hBt,hBB]
  by_cases ht : t=0
  · have hx : x=0 := by rw [ht] at hts; nlinarith [sq_nonneg y]
    refine ⟨A*Matrix.transpose B,?_,?_⟩
    · simpa only [hTop,hBottom] using gaussianBlockFeasible_gram A B
    · rw [hBt,Matrix.trace_mul_comm]
      change x=buresFidelity2 C D
      rw [hx,← htf,ht]
  · let R := buresRotation x y t
    have hR : Matrix.transpose R*R=1 := (buresRotation_orthogonal ht hts).1
    let V := B*Matrix.transpose R
    have hV : V*Matrix.transpose V=D := by
      dsimp [V]
      rw [Matrix.transpose_mul,Matrix.transpose_transpose]
      calc
        B*Matrix.transpose R*(R*Matrix.transpose B) =
          B*(Matrix.transpose R*R)*Matrix.transpose B := by simp only [Matrix.mul_assoc]
        _ = D := by rw [hR,Matrix.mul_one,hBottom]
    have hCross : A*Matrix.transpose V=A*R*Matrix.transpose B := by
      dsimp [V]
      rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
    refine ⟨A*R*Matrix.transpose B,?_,?_⟩
    · have h := gaussianBlockFeasible_gram A V
      rwa [hTop,hV,hCross] at h
    · calc
        Matrix.trace (A*R*Matrix.transpose B)=Matrix.trace ((B*A)*R) := by
          rw [hBt,Matrix.trace_mul_comm (A*R) B,Matrix.mul_assoc]
        _ = t := buresRotation_trace (B*A) ht hts
        _ = buresFidelity2 C D := htf

end Mukanov

namespace Mukanov
open Set
open scoped MatrixOrder Matrix.Norms.L2Operator

/-- The finite covariance optimization has exactly the source Bures value,
with the supremum attained for singular as well as nonsingular inputs. -/
theorem bures_cross_trace_supremum {C D : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    sSup {z : ℝ | ∃ K : Mat2, GaussianBlockFeasible C D K ∧ z=Matrix.trace K} =
      buresFidelity2 C D := by
  obtain ⟨K,hK,hv⟩ := bures_cross_trace_attained hC hD
  have hb : BddAbove {z : ℝ | ∃ K : Mat2, GaussianBlockFeasible C D K ∧ z=Matrix.trace K} := by
    refine ⟨buresFidelity2 C D,?_⟩
    rintro z ⟨L,hL,rfl⟩
    exact bures_cross_trace_le hC hD hL
  apply le_antisymm
  · have hne : {z : ℝ | ∃ L : Mat2, GaussianBlockFeasible C D L ∧ z=Matrix.trace L}.Nonempty :=
      ⟨Matrix.trace K,K,hK,rfl⟩
    apply csSup_le hne
    rintro z ⟨L,hL,rfl⟩
    exact bures_cross_trace_le hC hD hL
  · exact le_csSup hb ⟨K,hK,hv.symm⟩

end Mukanov

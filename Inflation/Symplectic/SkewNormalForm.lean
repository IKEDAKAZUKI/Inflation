import Inflation.Symplectic.SkewComplement

/-! An oriented real four-dimensional skew normal form, including repeated roots.
The second plane uses a nonzero projection of a genuine Gram eigenvector. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Inflation.Sp4
open InnerProductSpace

def pairedDiagonal (nu mu : ℝ) : Phase :=
  Matrix.diagonal (fun i => if i.1=0 then nu else mu)

def planeColumns (e f g h : PhaseVec) : (Fin 2 × Fin 2) → PhaseVec := fun i =>
  if i.1=0 then (if i.2=0 then e else f) else (if i.2=0 then g else h)

def planeMatrix (e f g h : PhaseVec) : Phase := fun i j => planeColumns e f g h j i

/-- The actual Gram eigenvector in the complement produces the second plane. -/
theorem skew_two_positive_planes (K : Phase) (hSkew : K.transpose = -K)
    (hK : Matrix.det K ≠ 0) :
    ∃ (nu mu : ℝ) (e f g h : PhaseVec),
      0 < nu ∧ 0 < mu ∧ ‖e‖=1 ∧ ‖f‖=1 ∧ ‖g‖=1 ∧ ‖h‖=1 ∧
      inner ℝ e f=0 ∧ inner ℝ e g=0 ∧ inner ℝ e h=0 ∧
      inner ℝ f g=0 ∧ inner ℝ f h=0 ∧ inner ℝ g h=0 ∧
      act K e=(-nu) • f ∧ act K f=nu • e ∧
      act K g=(-mu) • h ∧ act K h=mu • g := by
  obtain ⟨nu,e,f,hn,he,hf,hef,hKe,hKf⟩ := skew_positive_plane K hSkew hK
  obtain ⟨lam,g,hl,hg,heg,hfg,heig⟩ :=
    skew_complement_eigenvector K hSkew hK nu e f he hf hef hKe hKf
  let mu := Real.sqrt lam
  have hm : 0 < mu := Real.sqrt_pos.mpr hl
  have hm2 : mu^2=lam := Real.sq_sqrt hl.le
  have hK2 : K*K = -(K.transpose*K) := by rw [hSkew,neg_mul,neg_neg]
  have hKKg : act K (act K g)=(-lam) • g := by
    rw [act_mul,hK2,act_neg,heig,neg_smul]
  have hnorm : ‖act K g‖^2=lam := by
    rw [← real_inner_self_eq_norm_sq,act_inner_left,act_mul,heig,
      inner_smul_right,real_inner_self_eq_norm_sq,hg]
    ring
  let h := (-mu⁻¹) • act K g
  have hh2 : ‖h‖^2=1 := by
    dsimp [h]
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,neg_sq,inv_pow,hnorm,hm2]
    exact inv_mul_cancel₀ hl.ne'
  have hh : ‖h‖=1 := by nlinarith only [hh2,norm_nonneg h]
  have hgh : inner ℝ g h=0 := by
    dsimp [h]
    rw [inner_smul_right,skew_self_inner K hSkew g,mul_zero]
  have heKg : inner ℝ e (act K g)=0 := by
    calc
      _ = inner ℝ (act K.transpose e) g := by
        simpa only [Matrix.transpose_transpose] using (act_inner_left K.transpose e g).symm
      _ = 0 := by rw [hSkew,act_neg,hKe,inner_neg_left,inner_smul_left,hfg]; simp
  have hfKg : inner ℝ f (act K g)=0 := by
    calc
      _ = inner ℝ (act K.transpose f) g := by
        simpa only [Matrix.transpose_transpose] using (act_inner_left K.transpose f g).symm
      _ = 0 := by rw [hSkew,act_neg,hKf,inner_neg_left,inner_smul_left,heg]; simp
  have heh : inner ℝ e h=0 := by dsimp [h]; rw [inner_smul_right,heKg,mul_zero]
  have hfh : inner ℝ f h=0 := by dsimp [h]; rw [inner_smul_right,hfKg,mul_zero]
  refine ⟨nu,mu,e,f,g,h,hn,hm,he,hf,hg,hh,hef,heg,heh,hfg,hfh,hgh,hKe,hKf,?_,?_⟩
  · dsimp [h]
    rw [smul_smul]
    have hc : (-mu)*(-mu⁻¹)=1 := by field_simp
    rw [hc,one_smul]
  · dsimp [h]
    rw [map_smul,hKKg,smul_smul]
    have hc : (-mu⁻¹)*(-lam)=mu := by rw [← hm2]; field_simp
    rw [hc]

theorem plane_columns_orthonormal (e f g h : PhaseVec)
    (he : ‖e‖=1) (hf : ‖f‖=1) (hg : ‖g‖=1) (hh : ‖h‖=1)
    (hef : inner ℝ e f=0) (heg : inner ℝ e g=0) (heh : inner ℝ e h=0)
    (hfg : inner ℝ f g=0) (hfh : inner ℝ f h=0) (hgh : inner ℝ g h=0) :
    Orthonormal ℝ (planeColumns e f g h) := by
  have hfe : inner ℝ f e=0 := (real_inner_comm e f).trans hef
  have hge : inner ℝ g e=0 := (real_inner_comm e g).trans heg
  have hhe : inner ℝ h e=0 := (real_inner_comm e h).trans heh
  have hgf : inner ℝ g f=0 := (real_inner_comm f g).trans hfg
  have hhf : inner ℝ h f=0 := (real_inner_comm f h).trans hfh
  have hhg : inner ℝ h g=0 := (real_inner_comm g h).trans hgh
  rw [orthonormal_iff_ite]
  rintro ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp [planeColumns,real_inner_self_eq_norm_sq,he,hf,hg,hh,hef,heg,heh,hfg,hfh,hgh,
      hfe,hge,hhe,hgf,hhf,hhg]

theorem plane_matrix_orthogonal (e f g h : PhaseVec)
    (hb : Orthonormal ℝ (planeColumns e f g h)) :
    (planeMatrix e f g h).transpose*planeMatrix e f g h=1 := by
  ext i j
  have hi := orthonormal_iff_ite.mp hb j i
  by_cases hij : i=j
  · subst j
    simpa only [planeMatrix,Matrix.mul_apply,Matrix.transpose_apply,
      EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,Matrix.one_apply,
      if_pos rfl] using hi
  · have hji : j ≠ i := Ne.symm hij
    simpa only [planeMatrix,Matrix.mul_apply,Matrix.transpose_apply,
      EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,Matrix.one_apply,
      if_neg hij,if_neg hji] using hi

theorem plane_matrix_intertwining (K : Phase) (nu mu : ℝ) (e f g h : PhaseVec)
    (hKe : act K e=(-nu) • f) (hKf : act K f=nu • e)
    (hKg : act K g=(-mu) • h) (hKh : act K h=mu • g) :
    K*planeMatrix e f g h=planeMatrix e f g h*(pairedDiagonal nu mu*omega4) := by
  ext i ⟨s,a⟩
  fin_cases s <;> fin_cases a
  · have hc := congrArg (fun v : PhaseVec => v i) hKe
    simpa [act_apply,Matrix.mulVec,dotProduct,planeMatrix,planeColumns,pairedDiagonal,
      omega4,Mat2.omega,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,mul_comm] using hc
  · have hc := congrArg (fun v : PhaseVec => v i) hKf
    simpa [act_apply,Matrix.mulVec,dotProduct,planeMatrix,planeColumns,pairedDiagonal,
      omega4,Mat2.omega,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,mul_comm] using hc
  · have hc := congrArg (fun v : PhaseVec => v i) hKg
    simpa [act_apply,Matrix.mulVec,dotProduct,planeMatrix,planeColumns,pairedDiagonal,
      omega4,Mat2.omega,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,mul_comm] using hc
  · have hc := congrArg (fun v : PhaseVec => v i) hKh
    simpa [act_apply,Matrix.mulVec,dotProduct,planeMatrix,planeColumns,pairedDiagonal,
      omega4,Mat2.omega,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,mul_comm] using hc

/-- Exact real skew normal form, with two positive frequencies in arbitrary order. -/
theorem skew_normal_form (K : Phase) (hSkew : K.transpose = -K) (hK : Matrix.det K ≠ 0) :
    ∃ (nu mu : ℝ) (O : Phase), 0 < nu ∧ 0 < mu ∧ O.transpose*O=1 ∧
      O.transpose*K*O=pairedDiagonal nu mu*omega4 := by
  obtain ⟨nu,mu,e,f,g,h,hn,hm,he,hf,hg,hh,hef,heg,heh,hfg,hfh,hgh,hKe,hKf,hKg,hKh⟩ :=
    skew_two_positive_planes K hSkew hK
  let O := planeMatrix e f g h
  have ho : O.transpose*O=1 :=
    plane_matrix_orthogonal e f g h (plane_columns_orthonormal e f g h he hf hg hh hef heg heh hfg hfh hgh)
  refine ⟨nu,mu,O,hn,hm,ho,?_⟩
  rw [mul_assoc,plane_matrix_intertwining K nu mu e f g h hKe hKf hKg hKh,← mul_assoc,ho,one_mul]

end Inflation.Sp4

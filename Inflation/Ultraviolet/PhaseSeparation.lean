import Inflation.Ultraviolet.ChannelPeriodicity

namespace Inflation
open Filter Topology Set
open scoped Matrix.Norms.L2Operator

/-- The manuscript phase family, without assuming its determinant gap. -/
noncomputable def phaseOrbit (theta : ℝ) (F : Mat4) (phi : ℝ) : Mat4 :=
  bsRotation4 theta * F * bsRotation4 (-theta-phi)

lemma bsRotation4_add (a b : ℝ) : bsRotation4 (a+b)=bsRotation4 a*bsRotation4 b := by
  unfold bsRotation4
  rw [BS4.rotation_add,BS4.toMat4_mul]

lemma phaseOrbit_factor (theta : ℝ) (F : Mat4) (phi : ℝ) :
    phaseOrbit theta F phi=phaseOrbit theta F 0*bsRotation4 (-phi) := by
  simp only [phaseOrbit, sub_zero]
  rw [sub_eq_add_neg, bsRotation4_add]
  simp only [mul_assoc]

lemma phaseOrbit_symplectic (theta phi : ℝ) {F : Mat4} (hF : IsPaperSymplectic F) :
    IsPaperSymplectic (phaseOrbit theta F phi) :=
  paperSymplectic_mul (paperSymplectic_mul (bsRotation4_symplectic theta) hF)
    (bsRotation4_symplectic (-theta-phi))

lemma phaseOrbit_zero_error (theta : ℝ) (F : Mat4) :
    ‖phaseOrbit theta F 0-1‖ ≤ ‖F-1‖ := by
  have he : phaseOrbit theta F 0-1=
      bsRotation4 theta*(F-1)*(bsRotation4 theta).transpose := by
    simp only [phaseOrbit,sub_zero,bsRotation4_transpose,Matrix.mul_sub,
      Matrix.sub_mul,mul_one,bsRotation4_mul_neg]
  rw [he]
  have hb := covariance_congruence_norm (bsRotation4 theta) (F-1)
  simpa only [bsRotation4_opNorm,one_pow,one_mul] using hb

lemma systemBlock_mul_bs_neg_halfPi (M : Mat4) :
    systemBlock (M*bsRotation4 (-(Real.pi/2)))=environmentBlock M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [systemBlock,environmentBlock,bsRotation4,BS4.toMat4,BS4.rotation,
      BS4.modeMatrix,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]

lemma phaseOrbit_halfPi_block (theta : ℝ) (F : Mat4) :
    systemBlock (phaseOrbit theta F (Real.pi/2))=environmentBlock (phaseOrbit theta F 0) := by
  rw [phaseOrbit_factor,systemBlock_mul_bs_neg_halfPi]

lemma environmentBlock_sub_one (M : Mat4) : environmentBlock (M-1)=environmentBlock M := by
  ext i j
  simp [environmentBlock,Matrix.one_apply]

/-- Symplectic block identity replaces orientation and singular-value arguments. -/
theorem phaseOrbit_determinant_gap (theta : ℝ) {F : Mat4} (hF : IsPaperSymplectic F) :
    1-2*‖F-1‖^2 ≤ Matrix.det (systemBlock (phaseOrbit theta F 0))-
      Matrix.det (systemBlock (phaseOrbit theta F (Real.pi/2))) := by
  let M := phaseOrbit theta F 0
  have hsum := symplectic_block_det_sum_one (paperSymplectic_topLeft (phaseOrbit_symplectic theta 0 hF))
  have hb : ‖environmentBlock M‖ ≤ ‖F-1‖ := by
    rw [← environmentBlock_sub_one M]
    exact (block12_opNorm_le (M-1)).trans (phaseOrbit_zero_error theta F)
  have hd := abs_det_le_opNorm_sq (environmentBlock M)
  have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [phaseOrbit_halfPi_block]
  change 1-2*‖F-1‖^2 ≤ Matrix.det (systemBlock M)-Matrix.det (environmentBlock M)
  change Matrix.det (systemBlock M)+Matrix.det (environmentBlock M)=1 at hsum
  nlinarith [le_abs_self (Matrix.det (environmentBlock M))]

/-- Both determinant bounds stated separately in the manuscript follow. -/
theorem phaseOrbit_block_bounds (theta : ℝ) {F : Mat4} (hF : IsPaperSymplectic F)
    (hsmall : ‖F-1‖ ≤ 1) :
    (1-‖F-1‖)^2 ≤ Matrix.det (systemBlock (phaseOrbit theta F 0)) ∧
    |Matrix.det (systemBlock (phaseOrbit theta F (Real.pi/2)))| ≤ ‖F-1‖^2 := by
  let M := phaseOrbit theta F 0
  have hb : ‖environmentBlock M‖ ≤ ‖F-1‖ := by
    rw [← environmentBlock_sub_one M]
    exact (block12_opNorm_le (M-1)).trans (phaseOrbit_zero_error theta F)
  have hd := (abs_det_le_opNorm_sq (environmentBlock M)).trans
    (pow_le_pow_left₀ (norm_nonneg _) hb 2)
  have hsum := symplectic_block_det_sum_one (paperSymplectic_topLeft (phaseOrbit_symplectic theta 0 hF))
  rw [phaseOrbit_halfPi_block]
  change (1-‖F-1‖)^2 ≤ Matrix.det (systemBlock M) ∧ |Matrix.det (environmentBlock M)| ≤ ‖F-1‖^2
  change Matrix.det (systemBlock M)+Matrix.det (environmentBlock M)=1 at hsum
  exact ⟨by nlinarith [norm_nonneg (F-1),le_abs_self (Matrix.det (environmentBlock M))],hd⟩

theorem phaseOrbit_distinct (theta : ℝ) {F : Mat4} (hF : IsPaperSymplectic F)
    (hsmall : ‖F-1‖ < (1/2:ℝ)) :
    Matrix.det (systemBlock (phaseOrbit theta F 0)) ≠
      Matrix.det (systemBlock (phaseOrbit theta F (Real.pi/2))) := by
  have hg := phaseOrbit_determinant_gap theta hF
  have hd := norm_nonneg (F-1)
  intro he
  rw [he,sub_self] at hg
  nlinarith

end Inflation

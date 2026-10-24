import Inflation.Modulation.PhysicalUVRate

/-! Quantitative BD-to-vacuum preparation error for the same physical flow. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Filter Topology
open scoped Matrix.Norms.L2Operator

theorem covariance_orthogonal_frame_bound (Q F : Mat4) (hQ : Q.transpose*Q=1) :
    ‖symplecticVacuumCovariance (Q*F)-(1/2:ℝ) • (1:Mat4)‖≤‖F-1‖+‖F-1‖^2/2 := by
  have hQQ : Q*Q.transpose=1 := mul_eq_one_comm.mp hQ
  have hv : Q*((1/2:ℝ) • (1:Mat4))*Q.transpose=(1/2:ℝ) • (1:Mat4) := by
    simp [Matrix.mul_smul,Matrix.smul_mul,hQQ]
  have he : symplecticVacuumCovariance (Q*F)-(1/2:ℝ) • (1:Mat4)=
      Q*(F*((1/2:ℝ) • (1:Mat4))*F.transpose-(1/2:ℝ) • (1:Mat4))*Q.transpose := by
    rw [Matrix.mul_sub,Matrix.sub_mul,hv]
    simp [symplecticVacuumCovariance,Matrix.transpose_mul,Matrix.mul_smul,Matrix.smul_mul,mul_assoc]
  rw [he]
  have h := covariance_congruence_norm Q (F*((1/2:ℝ) • (1:Mat4))*F.transpose-(1/2:ℝ) • (1:Mat4))
  rw [orthogonal4_opNorm hQ,one_pow,one_mul] at h
  exact h.trans (by simpa using covariance_near_identity_bound F (0:Mat4))

theorem physical_bd_covariance_rate (r m : ℝ) (hr : r ≠ 0)
    (W : ℝ → Mat4) (hW : NormalizedPhysicalFlow r m W) :
    ∃ C b : ℝ,0≤C ∧ 0<b ∧ ∀ t≥b,
      ‖symplecticVacuumCovariance (W t)-(1/2:ℝ) • (1:Mat4)‖≤C/t := by
  obtain ⟨C,b,hC,hb,hbound⟩ := physical_uv_inverse_rate r m hr W hW
  refine ⟨3*C/2,max b (max C 1),by positivity,
    lt_of_lt_of_le (by norm_num) ((le_max_right C 1).trans (le_max_right _ _)),?_⟩
  intro t ht
  have htb : b≤t := (le_max_left _ _).trans ht
  have htc : C≤t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have htpos : 0<t := hb.trans_le htb
  let F := physicalDressedFlow r m W t
  let Q := (physicalUVData r m).rawFrame t
  have hrestore : Q*F=W t := by
    dsimp [Q,F,physicalDressedFlow]
    rw [← mul_assoc,paperSymplectic_mul_inv (uv_rawFrame_symplectic _ _),one_mul]
  have hd : ‖F-1‖≤C/t := (hbound t htb).1
  have hd1 : ‖F-1‖≤1 := hd.trans ((div_le_one htpos).mpr htc)
  have h := covariance_orthogonal_frame_bound Q F (uv_rawFrame_orthogonal _ _)
  rw [hrestore] at h
  have hn := norm_nonneg (F-1)
  have hs : ‖F-1‖^2≤‖F-1‖ := by nlinarith
  have hle : ‖F-1‖+‖F-1‖^2/2≤(3*C/2)/t := by
    rw [show (3*C/2)/t=(3/2)*(C/t) by ring]
    nlinarith
  exact h.trans hle

end Inflation.Modulation

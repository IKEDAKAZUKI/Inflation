import Inflation.Modulation.EnvelopePerturbation
import Inflation.Modulation.PhysicalUVRate
import Inflation.Features.HarmonicStatistics

/-! The actual response fraction approaches its exact logarithmic harmonic
with a uniform preparation-scale error, retaining the physical final frame. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Features Filter Topology
open scoped Matrix.Norms.L2Operator

theorem feature_fraction_free_rotation (S : Mat4) (phi : ℝ) :
    featureEnvelopeFraction (observeRow (S*freeRotation4 phi))=featureEnvelopeFraction (observeRow S) := by
  obtain ⟨hS,hE⟩ := physical_free_row_rotation S phi
  change rowSq (curvatureRow (S*freeRotation4 phi))/
      (rowSq (curvatureRow (S*freeRotation4 phi))+rowSq (entropyRow (S*freeRotation4 phi)))=_
  rw [hS,hE,(common_free_rotation_invariants (curvatureRow S) (entropyRow S) phi).1,
    (common_free_rotation_invariants (curvatureRow S) (entropyRow S) phi).2.1]
  rfl

theorem feature_fraction_beamSplitter (S : Mat4) (theta : ℝ) :
    featureEnvelopeFraction (observeRow (S*bsRotation4 (-theta)))=
      envelope (curvatureRow S) (entropyRow S) theta := by
  change rowSq (curvatureRow (leadingResponse S theta))/
      (rowSq (curvatureRow (leadingResponse S theta))+rowSq (entropyRow (leadingResponse S theta)))=_
  rw [(physical_row_mixing S theta).1,(physical_row_mixing S theta).2,mixed_total]
  rfl

theorem row_product_observe (S A : Mat4) : Matrix.vecMul (observeRow S) A=observeRow (S*A) := rfl

theorem row_relative_matrix_error (w : Row4) (A Q : Mat4) (hQ : Q.transpose*Q=1) :
    ‖Matrix.vecMul (Matrix.vecMul w A) Q-Matrix.vecMul w Q‖≤
      rowProductConstant^3*‖A-1‖*‖Matrix.vecMul w Q‖ := by
  let v := Matrix.vecMul w Q
  have hv : w=Matrix.vecMul v Q⁻¹ := by
    dsimp [v]
    rw [Matrix.vecMul_vecMul,orthogonal4_inverse hQ,mul_eq_one_comm.mp hQ,Matrix.vecMul_one]
  have hnQ : ‖Q‖=1 := orthogonal4_opNorm hQ
  have hnQi : ‖Q⁻¹‖=1 := orthogonal4_inverse_opNorm hQ
  have hw : ‖w‖≤rowProductConstant*‖v‖ := by
    have h := row_product_norm v Q⁻¹
    rw [← hv,hnQi,mul_one] at h
    exact h
  have hid : Matrix.vecMul (Matrix.vecMul w A) Q-Matrix.vecMul w Q=
      Matrix.vecMul (Matrix.vecMul w (A-1)) Q := by
    rw [Matrix.vecMul_sub,Matrix.vecMul_one,Matrix.sub_vecMul]
  rw [hid]
  have h1 := row_product_norm (Matrix.vecMul w (A-1)) Q
  rw [hnQ,mul_one] at h1
  have h2 := mul_le_mul_of_nonneg_left (row_product_norm w (A-1)) rowProductConstant_pos.le
  have h3 := mul_le_mul_of_nonneg_right hw (norm_nonneg (A-1))
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg rowProductConstant)
  dsimp [v] at *
  nlinarith only [h1,h2,h4]

/-- The whole physical preparation family, uniformly over positive final scales. -/
theorem physical_envelope_preparation_rate (r m : ℝ) (hr : r ≠ 0)
    (W : ℝ → Mat4) (hW : NormalizedPhysicalFlow r m W) :
    ∃ C t0 : ℝ,0≤C ∧ 0<t0 ∧ ∀ ell t : ℝ,0<ell → t0≤t →
      |featureEnvelopeFraction (observeRow (fundamentalFlow W ell t))-
        envelope (curvatureRow (W ell)) (entropyRow (W ell)) (r*Real.log t/2)|≤C/t := by
  obtain ⟨CU,b,hCU,hb,hUV⟩ := physical_uv_inverse_rate r m hr W hW
  let K := rowProductConstant^3*CU
  have hK : 0≤K := mul_nonneg (pow_nonneg rowProductConstant_pos.le _) hCU
  let t0 := max b (max 1 (24*K))
  have ht0 : 0<t0 := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨36*K,t0,by positivity,ht0,?_⟩
  intro ell t hell ht
  have htpos : 0<t := ht0.trans_le ht
  have htb : b≤t := (le_max_left _ _).trans ht
  have htK : 24*K≤t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  let theta := (physicalUVData r m).theta t
  let Q := bsRotation4 (-theta)
  let A := (physicalDressedFlow r m W t)⁻¹
  let w := observeRow (W ell)
  let v := Matrix.vecMul w Q
  have hQ : Q.transpose*Q=1 := BS4.rotation4_orthogonal _
  have hv : v ≠ 0 := observed_row_ne_zero (W ell*Q)
    (paperSymplectic_mul (hW.2.2.1 ell hell) (bsRotation4_symplectic _))
  have he : ‖Matrix.vecMul (Matrix.vecMul w A) Q-v‖≤(K/t)*‖v‖ := by
    have h1 := row_relative_matrix_error w A Q hQ
    have h2 := mul_le_mul_of_nonneg_left (hUV t htb).2 (pow_nonneg rowProductConstant_pos.le 3)
    have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg v)
    apply h1.trans
    convert! h3 using 1
    dsimp [K]
    ring
  have hsmall : K/t≤1/24 := by apply (div_le_iff₀ htpos).mpr;linarith
  have herr := feature_fraction_relative_error (Matrix.vecMul (Matrix.vecMul w A) Q) v hv
    (K/t) (div_nonneg hK htpos.le) hsmall he
  have hrestore (s : ℝ) : W s=(physicalUVData r m).rawFrame s*physicalDressedFlow r m W s := by
    dsimp [physicalDressedFlow]
    rw [← mul_assoc,paperSymplectic_mul_inv (uv_rawFrame_symplectic _ _),one_mul]
  have hflow : fundamentalFlow W ell t=(W ell*A*Q)*freeRotation4 (-(t-1)) := by
    unfold fundamentalFlow
    rw [hrestore t,UVKernelData.rawFrame,Matrix.mul_inv_rev,Matrix.mul_inv_rev,
      bsRotation4_inv]
    change W ell*(A*(Q*(freeRotation4 (t-1))⁻¹))=_
    rw [free_rotation_inverse]
    simp only [mul_assoc]
  have htheta : theta=r*Real.log t/2 := by
    dsimp [theta,physicalUVData]
    rw [msUVData_theta _ _ _ (by norm_num) htpos]
    dsimp only [msConstantPhase]
    rw [div_one]
    ring
  rw [hflow,feature_fraction_free_rotation]
  have hvf : featureEnvelopeFraction v=envelope (curvatureRow (W ell)) (entropyRow (W ell)) (r*Real.log t/2) := by
    change featureEnvelopeFraction (observeRow (W ell*bsRotation4 (-theta)))=_
    rw [feature_fraction_beamSplitter,htheta]
  rw [← hvf]
  convert! herr using 1
  ring

/-- Equations 67-69 as a finite-preparation error estimate for the actual row. -/
theorem physical_harmonic_envelope_rate (r m : ℝ) (hr : r ≠ 0)
    (W : ℝ → Mat4) (hW : NormalizedPhysicalFlow r m W) (ell : ℝ) (hell : 0<ell) :
    ∃ psi C t0 : ℝ,0≤C ∧ 0<t0 ∧ ∀ t≥t0,
      |featureEnvelopeFraction (observeRow (fundamentalFlow W ell t))-
        (1/2+(rowInvariant (observeRow (W ell))/2)*Real.cos (r*Real.log t+psi))|≤C/t := by
  obtain ⟨C,t0,hC,ht0,hb⟩ := physical_envelope_preparation_rate r m hr W hW
  obtain ⟨psi,hpsi⟩ := logarithmic_harmonic_form (curvatureRow (W ell)) (entropyRow (W ell))
    (physical_row_total_pos _ (hW.2.2.1 ell hell)) r
  refine ⟨psi,C,t0,hC,ht0,?_⟩
  intro t ht
  have h := hb ell t hell ht
  rw [hpsi] at h
  have hamp : rowInvariant (observeRow (W ell))/2=envelopeAmplitude (curvatureRow (W ell)) (entropyRow (W ell)) := by
    change (2*envelopeAmplitude (curvatureRow (W ell)) (entropyRow (W ell)))/2=_
    ring
  rw [hamp]
  exact h

end Inflation.Modulation

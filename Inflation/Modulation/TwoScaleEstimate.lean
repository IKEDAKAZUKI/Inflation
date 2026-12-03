import Inflation.Modulation.ConnectionConstruction
import Inflation.Modulation.SharpLateFlow
import Inflation.Modulation.PhysicalUVRate
import Inflation.Modulation.RowOperatorBounds

/-! The finite-scale modulation estimate for every exponent below the decay gap. Constants and both
thresholds are chosen before either physical scale is quantified. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Filter Topology Set Features
open scoped Matrix.Norms.L2Operator

theorem two_scale_thresholds (A B g eps b : ℝ) (hg : 0<g) (heps : 0<eps) :
    ∃ ell0 t0 : ℝ,0<ell0 ∧ ell0≤1 ∧ 0<t0 ∧ b≤t0 ∧
      ∀ ell t : ℝ,0<ell → ell≤ell0 → t0≤t → A/t+B*ell^g<eps := by
  have hp : Tendsto (fun ell : ℝ => B*ell^g) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero,id_eq] using!
      ((tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))).rpow_const_nhds_zero hg).const_mul B
  have hs := hp.eventually (Iio_mem_nhds (by linarith : (0 : ℝ)<eps/2))
  obtain ⟨delta,hd,hball⟩ := Metric.mem_nhds_iff.mp hs
  have hu := (inverse_envelope_tendsto A).eventually (Iio_mem_nhds (by linarith : (0 : ℝ)<eps/2))
  obtain ⟨T,hT⟩ := eventually_atTop.mp hu
  refine ⟨min 1 (delta/2),max (max b T) 1,lt_min (by norm_num) (by positivity),min_le_left _ _,
    lt_of_lt_of_le (by norm_num) (le_max_right _ _),
    (le_max_left b T).trans (le_max_left _ _),?_⟩
  intro ell t hell hell0 ht
  have hdelta : ell<delta := by have hle := min_le_right (1 : ℝ) (delta/2);linarith
  have hsmall : B*ell^g<eps/2 := hball (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hell] using hdelta)
  have hbig := hT t ((le_max_right b T).trans ((le_max_left _ _).trans ht))
  linarith

theorem relativeResponse_scaled_dressed (r m : ℝ) (W : ℝ → Mat4) (ell t : ℝ) (hell : ell ≠ 0) :
    relativeResponse W ell t=rowInvariant
      (Matrix.vecMul (ell • observeRow (W ell)) (physicalDressedFlow r m W t)⁻¹) := by
  have hrestore (t : ℝ) : W t=(physicalUVData r m).rawFrame t*physicalDressedFlow r m W t := by
    dsimp [physicalDressedFlow]
    rw [← mul_assoc,paperSymplectic_mul_inv (uv_rawFrame_symplectic _ _),one_mul]
  rw [normalized_response_identity (physicalUVData r m) _ W hrestore,
    Matrix.smul_vecMul,rowInvariant_scale_all _ ell hell]
  congr 1

theorem physical_late_row_invariant_value (r m : ℝ) (hr : r ≠ 0)
    (W : ℝ → Mat4) (hW : NormalizedPhysicalFlow r m W) (L : Row4)
    (hL : Tendsto (fun x => lateScaling x*W x) (𝓝[>] (0 : ℝ)) (𝓝 (matrixFromRow L))) :
    L ≠ 0 ∧ rowInvariant L=sech (Real.pi*|r|/2) := by
  have hK := physicalPairingRow_ne_zero r m hr W hW
  have he := physicalPairingRow_eq_scaled_late r m hr W hW L hL
  have hL0 : L ≠ 0 := by intro hz;apply hK;rw [he,hz,smul_zero]
  refine ⟨hL0,?_⟩
  have hlim := late_invariant_limit W L hL0 hW.2.2.1 (scaled_matrix_curvature_limit W L hL)
  exact tendsto_nhds_unique hlim (physical_ordered_modulation_limit r m hr W hW).2

/-- The finite-scale estimate with independent positive cutoffs and the full exponent range. -/
theorem physical_two_scale_estimate (r m g : ℝ) (hr : r ≠ 0)
    (hg0 : 0<g) (hg : g<decayGap r m) (W : ℝ → Mat4)
    (hW : NormalizedPhysicalFlow r m W) :
    ∃ C1 C2 ell0 t0 : ℝ,0≤C1 ∧ 0≤C2 ∧ 0<ell0 ∧ 0<t0 ∧
      ∀ ell t : ℝ,0<ell → ell≤ell0 → t0≤t →
        |relativeResponse W ell t-sech (Real.pi*|r|/2)|≤C1/t+C2*ell^g := by
  obtain ⟨L,hL⟩ := physical_scaled_matrix_limit_exists r m hr W hW
  obtain ⟨hL0,hvalue⟩ := physical_late_row_invariant_value r m hr W hW L hL
  obtain ⟨CL,hCL,hlate⟩ := physical_late_row_sharp_rate r m g hr hg0 hg W hW L hL
  obtain ⟨CU,b,hCU,hb,hUV⟩ := physical_uv_inverse_rate r m hr W hW
  obtain ⟨K,eps,hK,heps,htransfer⟩ := two_scale_error_transfer L hL0
  have hrow := rowProductConstant_pos
  let A := rowProductConstant*‖L‖*CU
  let B := 2*rowProductConstant*CL
  let base := max b (max CU 1)
  obtain ⟨ell0,t0,hell0,hell01,ht0,hbase,hsmall⟩ := two_scale_thresholds A B g eps base hg0 heps
  refine ⟨K*A,K*B,ell0,t0,by dsimp [A];positivity,by dsimp [B];positivity,hell0,ht0,?_⟩
  intro ell t hell hellMax ht
  have htb : b≤t := (le_max_left _ _).trans (hbase.trans ht)
  have htc : CU≤t := (le_max_left _ _).trans ((le_max_right _ _).trans (hbase.trans ht))
  have htpos : 0<t := ht0.trans_le ht
  have hi := (hUV t htb).2
  have hi1 : ‖(physicalDressedFlow r m W t)⁻¹-1‖≤1 :=
    hi.trans ((div_le_one htpos).mpr htc)
  have hnorm := norm_le_two_of_unit_error hi1
  have hLate := hlate ell hell (hellMax.trans hell01)
  let v := ell • observeRow (W ell)
  let J := (physicalDressedFlow r m W t)⁻¹
  have hprod : ‖Matrix.vecMul v J-L‖≤A/t+B*ell^g := by
    have h := row_product_difference v L J
    have h1 := mul_le_mul_of_nonneg_left hLate (le_of_lt rowProductConstant_pos)
    have h2 := mul_le_mul h1 hnorm (norm_nonneg J)
      (mul_nonneg rowProductConstant_pos.le (mul_nonneg hCL.le (Real.rpow_nonneg hell.le g)))
    have h3 := mul_le_mul_of_nonneg_left hi (mul_nonneg rowProductConstant_pos.le (norm_nonneg L))
    calc
      _ ≤ rowProductConstant*‖v-L‖*‖J‖+rowProductConstant*‖L‖*‖J-1‖ := h
      _ ≤ (rowProductConstant*(CL*ell^g))*2+rowProductConstant*‖L‖*(CU/t) := add_le_add h2 h3
      _ = A/t+B*ell^g := by dsimp [A,B];ring
  have hf := htransfer (Matrix.vecMul v J) (A/t) (B*ell^g) hprod
    (hsmall ell t hell hellMax ht)
  rw [relativeResponse_scaled_dressed r m W ell t hell.ne',← hvalue]
  convert! hf using 1
  ring

end Inflation.Modulation

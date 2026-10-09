import Inflation.MukhanovSasaki.InteractionKernel
import Inflation.Analysis.ConditionalPrimitive

namespace Inflation
open Filter Topology Set MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable def msFastPrimitive (r t : ℝ) : Mat4 :=
  (Real.sin (2*t)/2) • msModeTensor r msQuadratureZ-
    (Real.cos (2*t)/2) • msModeTensor r msQuadratureQ
noncomputable def msFastConstant (r : ℝ) : ℝ :=
  (‖msModeTensor r msQuadratureZ‖+‖msModeTensor r msQuadratureQ‖)/2
noncomputable def msConstantPhase (r xStar x : ℝ) : ℝ := (r/2)*Real.log (x/xStar)

lemma msOscillatoryKernel_scalar (r t : ℝ) :
    msOscillatoryKernel r t=Real.cos (2*t) • msModeTensor r msQuadratureZ+
      Real.sin (2*t) • msModeTensor r msQuadratureQ := by
  ext i j
  rcases i with ⟨im,iq⟩; rcases j with ⟨jm,jq⟩
  fin_cases im <;> fin_cases jm <;>
    simp [msOscillatoryKernel,msOscillatoryQuadrature,msModeTensor,fromBlocks] <;> ring

lemma msFastPrimitive_derivative (r t : ℝ) :
    HasDerivAt (msFastPrimitive r) (msOscillatoryKernel r t) t := by
  have hsin : HasDerivAt (fun u : ℝ => Real.sin (2*u)/2) (Real.cos (2*t)) t := by
    simpa [id_eq] using (((hasDerivAt_id t).const_mul 2).sin.div_const 2)
  have hcos : HasDerivAt (fun u : ℝ => Real.cos (2*u)/2) (-Real.sin (2*t)) t := by
    simpa [id_eq, neg_div] using (((hasDerivAt_id t).const_mul 2).cos.div_const 2)
  have hh := (hsin.smul_const (msModeTensor r msQuadratureZ)).sub
    (hcos.smul_const (msModeTensor r msQuadratureQ))
  rw [msOscillatoryKernel_scalar]
  change HasDerivAt ((fun u : ℝ => (Real.sin (2*u)/2) • msModeTensor r msQuadratureZ) -
    (fun u : ℝ => (Real.cos (2*u)/2) • msModeTensor r msQuadratureQ)) _ t
  simpa only [neg_smul,sub_neg_eq_add] using hh

lemma msFastPrimitive_bound (r t : ℝ) : ‖msFastPrimitive r t‖ ≤ msFastConstant r := by
  have hs := Real.abs_sin_le_one (2*t)
  have hc := Real.abs_cos_le_one (2*t)
  have hb := norm_sub_le ((Real.sin (2*t)/2) • msModeTensor r msQuadratureZ)
    ((Real.cos (2*t)/2) • msModeTensor r msQuadratureQ)
  simp only [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hb
  have hs' := mul_le_mul_of_nonneg_right hs (norm_nonneg (msModeTensor r msQuadratureZ))
  have hc' := mul_le_mul_of_nonneg_right hc (norm_nonneg (msModeTensor r msQuadratureQ))
  unfold msFastPrimitive msFastConstant at *
  nlinarith only [hb,hs',hc']

lemma msOscillatoryKernel_bound (r t : ℝ) : ‖msOscillatoryKernel r t‖ ≤ 2*msFastConstant r := by
  rw [msOscillatoryKernel_scalar]
  have hb := norm_add_le (Real.cos (2*t) • msModeTensor r msQuadratureZ)
    (Real.sin (2*t) • msModeTensor r msQuadratureQ)
  simp only [norm_smul,Real.norm_eq_abs] at hb
  have hc := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (2*t))
    (norm_nonneg (msModeTensor r msQuadratureZ))
  have hs := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (2*t))
    (norm_nonneg (msModeTensor r msQuadratureQ))
  unfold msFastConstant
  linarith

lemma msConstantPhase_derivative (r : ℝ) {xStar x : ℝ} (hs : 0<xStar) (hx : 0<x) :
    HasDerivAt (msConstantPhase r xStar) (r/(2*x)) x := by
  have h := (((hasDerivAt_id x).div_const xStar).log (div_ne_zero hx.ne' hs.ne')).const_mul (r/2)
  have he : (r/2)*(1/xStar/(x/xStar)) = r/(2*x) := by
    field_simp [hs.ne', hx.ne']
  change HasDerivAt (fun y : ℝ => (r/2)*Real.log (y/xStar)) _ x
  simpa only [id_eq, he] using h

lemma kBS4_commutes_rotation (theta : ℝ) : BS4.kBS4*bsRotation4 theta=bsRotation4 theta*BS4.kBS4 := by
  rw [bsRotation4_scalar_form]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,one_mul,mul_one]

/-- Differentiate the actual two-sided dressing with ordered matrix products. -/
lemma rotateKernel_derivative {theta : ℝ → ℝ} {J : ℝ → Mat4} {theta' x : ℝ} {J' : Mat4}
    (ht : HasDerivAt theta theta' x) (hJ : HasDerivAt J J' x) :
    HasDerivAt (fun u => rotateKernel (theta u) (J u))
      (rotateKernel (theta x) J'+theta' • rotateKernel (theta x) (J x*BS4.kBS4-BS4.kBS4*J x)) x := by
  have hp := (bsRotation4_hasDerivAt (theta x)).scomp x ht
  have hm := (bsRotation4_hasDerivAt (-theta x)).scomp x ht.neg
  have hh := (hm.mul hJ).mul hp
  have he : ((-theta') • (BS4.kBS4*bsRotation4 (-theta x))*J x+
      bsRotation4 (-theta x)*J')*bsRotation4 (theta x)+
      (bsRotation4 (-theta x)*J x)*(theta' • (BS4.kBS4*bsRotation4 (theta x))) =
      rotateKernel (theta x) J'+theta' • rotateKernel (theta x) (J x*BS4.kBS4-BS4.kBS4*J x) := by
    rw [kBS4_commutes_rotation (-theta x)]
    simp only [rotateKernel,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.mul_sub,Matrix.sub_mul,smul_sub,neg_smul,Matrix.neg_mul,Matrix.mul_assoc]
    abel
  change HasDerivAt ((fun u => bsRotation4 (-theta u))*J*(fun u => bsRotation4 (theta u))) _ x
  simp only [Function.comp_apply,Pi.mul_apply,Pi.neg_apply] at hh
  rw [he] at hh
  exact hh

noncomputable def msRotatedFast (r xStar x : ℝ) : Mat4 :=
  rotateKernel (msConstantPhase r xStar x) (msFastPrimitive r (x-xStar))
noncomputable def msBoundaryTerm (r xStar x : ℝ) : Mat4 := (1/x) • msRotatedFast r xStar x
noncomputable def msDressedOscillation (r xStar x : ℝ) : Mat4 :=
  rotateKernel (msConstantPhase r xStar x) ((1/x) • msOscillatoryKernel r (x-xStar))
noncomputable def msDifferentiatedRemainder (r xStar x : ℝ) : Mat4 :=
  (-1/x^2) • msRotatedFast r xStar x+(r/(2*x^2)) •
    rotateKernel (msConstantPhase r xStar x)
      (msFastPrimitive r (x-xStar)*BS4.kBS4-BS4.kBS4*msFastPrimitive r (x-xStar))

lemma msBoundaryTerm_derivative (r : ℝ) {xStar x : ℝ} (hs : 0<xStar) (hx : 0<x) :
    HasDerivAt (msBoundaryTerm r xStar)
      (msDressedOscillation r xStar x+msDifferentiatedRemainder r xStar x) x := by
  have hJ : HasDerivAt (fun u => msFastPrimitive r (u-xStar)) (msOscillatoryKernel r (x-xStar)) x := by
    have hh := (msFastPrimitive_derivative r (x-xStar)).scomp x ((hasDerivAt_id x).sub_const xStar)
    simpa only [one_smul,Function.comp_def,id_eq] using hh
  have hrot := rotateKernel_derivative (msConstantPhase_derivative r hs hx) hJ
  have hi : HasDerivAt (fun u : ℝ => 1/u) (-1/x^2) x := by
    simp only [one_div]
    change HasDerivAt ((id : ℝ → ℝ)⁻¹) _ x
    simpa only [id_eq, neg_div, one_div] using (hasDerivAt_id x).inv hx.ne'
  have hh := hi.smul hrot
  have he : (-1/x^2) • msRotatedFast r xStar x+(1/x) •
      (rotateKernel (msConstantPhase r xStar x) (msOscillatoryKernel r (x-xStar))+
        (r/(2*x)) • rotateKernel (msConstantPhase r xStar x)
          (msFastPrimitive r (x-xStar)*BS4.kBS4-BS4.kBS4*msFastPrimitive r (x-xStar)))=
      msDressedOscillation r xStar x+msDifferentiatedRemainder r xStar x := by
    simp only [msDressedOscillation,msDifferentiatedRemainder,rotateKernel,
      Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_smul]
    have heq : (1/x)*(r/(2*x))=r/(2*x^2) := by field_simp <;> ring
    rw [heq]
    abel
  change HasDerivAt ((fun u : ℝ => 1/u) •
    (fun u => rotateKernel (msConstantPhase r xStar u) (msFastPrimitive r (u-xStar)))) _ x
  dsimp only [msRotatedFast] at he
  rw [add_comm] at he
  simpa only [Pi.smul_apply, he] using hh

lemma msBoundaryTerm_bound (r xStar : ℝ) {x : ℝ} (hx : 0<x) :
    ‖msBoundaryTerm r xStar x‖ ≤ msFastConstant r/x := by
  unfold msBoundaryTerm msRotatedFast
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr hx)]
  exact (mul_le_mul_of_nonneg_left
    ((rotateKernel_opNorm_le _ _).trans (msFastPrimitive_bound _ _)) (one_div_nonneg.mpr hx.le)).trans_eq (by ring)

lemma msDifferentiatedRemainder_bound (r xStar : ℝ) {x : ℝ} (hx : 0<x) :
    ‖msDifferentiatedRemainder r xStar x‖ ≤ msFastConstant r*(1+|r|)/x^2 := by
  let J := msFastPrimitive r (x-xStar)
  have hJ := msFastPrimitive_bound r (x-xStar)
  have hrot := (rotateKernel_opNorm_le (msConstantPhase r xStar x) J).trans hJ
  have hcomm : ‖J*BS4.kBS4-BS4.kBS4*J‖ ≤ 2*msFastConstant r := by
    apply (norm_sub_le _ _).trans
    have h1 := norm_mul_le J BS4.kBS4
    have h2 := norm_mul_le BS4.kBS4 J
    rw [kBS4_opNorm,mul_one] at h1
    rw [kBS4_opNorm,one_mul] at h2
    dsimp [J] at *
    linarith
  have hc := (rotateKernel_opNorm_le (msConstantPhase r xStar x) (J*BS4.kBS4-BS4.kBS4*J)).trans hcomm
  have hb := norm_add_le ((-1/x^2) • msRotatedFast r xStar x)
    ((r/(2*x^2)) • rotateKernel (msConstantPhase r xStar x) (J*BS4.kBS4-BS4.kBS4*J))
  simp only [norm_smul,Real.norm_eq_abs,abs_div,abs_neg,abs_one,
    abs_of_nonneg (sq_nonneg x),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hb
  have h1 := mul_le_mul_of_nonneg_left hrot (one_div_nonneg.mpr (sq_nonneg x))
  have h2 := mul_le_mul_of_nonneg_left hc (div_nonneg (abs_nonneg r) (by positivity : 0 ≤ 2*x^2))
  change ‖msDifferentiatedRemainder r xStar x‖ ≤ _
  dsimp [msDifferentiatedRemainder,msRotatedFast,J] at *
  calc
    _ ≤ _ := hb
    _ ≤ (1/x^2)*msFastConstant r + (|r|/(2*x^2))*(2*msFastConstant r) :=
      add_le_add h1 h2
    _ = _ := by ring

end Inflation

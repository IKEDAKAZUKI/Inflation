import Mukanov.Symplectic.FundamentalEvolution
import Mukanov.Persistent.UVConstruction
import Mukanov.Analysis.DressedEstimates
import Mukanov.Symplectic.RawGauge
import Mukanov.Analysis.VolterraConstruction
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Algebra.Support

/-! Quantitative canonical normalization, restoration of the physical frame,
and finite-interval continuation. All objects below are derived from the
existing Volterra construction; manuscript-level residual assumptions remain explicit. -/

/-! ## Symplectic/NormalizedUniqueness -/
namespace Mukanov
open Filter Topology Set
open scoped Matrix.Norms.L2Operator

/-- Normalization fixes the residual constant between fundamental matrices.
The domains may have different finite cutoffs. -/
theorem normalized_fundamental_unique {F G K : ℝ → Mat4} {a b : ℝ}
    (hF : ∀ x ∈ Ioi a, HasDerivAt F (K x * F x) x)
    (hG : ∀ x ∈ Ioi b, HasDerivAt G (K x * G x) x)
    (hK : ∀ x ∈ Ioi a, (K x).transpose * omega4 + omega4 * K x = 0)
    (htF : Tendsto F atTop (𝓝 (1 : Mat4)))
    (htG : Tendsto G atTop (𝓝 (1 : Mat4))) :
    ∀ x ∈ Ioi (max a b), F x = G x := by
  have hs := normalized_fundamental_symplectic hF hK htF
  have hax {x : ℝ} (hx : x ∈ Ioi (max a b)) : a < x := (le_max_left a b).trans_lt hx
  have hbx {x : ℝ} (hx : x ∈ Ioi (max a b)) : b < x := (le_max_right a b).trans_lt hx
  let J : ℝ → Mat4 := fun x => (F x)⁻¹ * G x
  have hd : ∀ x ∈ Ioi (max a b), HasDerivAt J (0 : Mat4) x := by
    intro x hx
    have hj := (symplectic_inverse_hasDerivAt hs (hax hx)
      (hF x (hax hx)) (hK x (hax hx))).mul (hG x (hbx hx))
    have he : -((F x)⁻¹ * K x) * G x + (F x)⁻¹ * (K x * G x) = 0 := by noncomm_ring
    change HasDerivAt ((fun y => (F y)⁻¹) * G) (0 : Mat4) x
    rw [he] at hj
    exact hj
  have hc : ∀ x ∈ Ioi (max a b), ∀ y ∈ Ioi (max a b), J x = J y := by
    intro x hx y hy
    exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (max a b)).isPreconnected
      (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hd z hz).deriv) hx hy
  have htrans : Tendsto (fun x => (F x).transpose) atTop (𝓝 (1 : Mat4)) := by
    simpa only [Function.comp_def, transpose4CLM_apply, Matrix.transpose_one] using
      (transpose4CLM.continuous.tendsto (1 : Mat4)).comp htF
  have hi0 : Tendsto (fun x => -omega4 * (F x).transpose * omega4) atTop (𝓝 (1 : Mat4)) := by
    have h : Tendsto (fun x => -omega4 * (F x).transpose * omega4) atTop
        (𝓝 (-omega4 * (1:Mat4) * omega4)) :=
      (tendsto_const_nhds.mul htrans).mul tendsto_const_nhds
    simpa only [mul_one, neg_mul, omega4_mul_self, neg_neg] using h
  have hi : Tendsto (fun x => (F x)⁻¹) atTop (𝓝 (1 : Mat4)) := by
    apply hi0.congr'
    filter_upwards [eventually_gt_atTop a] with x hx
    exact (paperSymplectic_inverse_formula (hs x hx)).symm
  have ht : Tendsto J atTop (𝓝 (1 : Mat4)) := by
    simpa only [one_mul] using hi.mul htG
  intro x hx
  have hconst : Tendsto J atTop (𝓝 (J x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (max a b)] with y hy
    exact hc x hx y hy
  have hJ : J x = 1 := tendsto_nhds_unique hconst ht
  have he := congrArg (fun A : Mat4 => F x * A) hJ
  change F x * ((F x)⁻¹ * G x) = F x * 1 at he
  rw [← mul_assoc, paperSymplectic_mul_inv (hs x (hax hx)), one_mul, mul_one] at he
  exact he.symm

end Mukanov

/-! ## Persistent/UVCanonicalBounds -/
namespace Mukanov
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator

/-- A fixed linearization constant, independent of preparation scale. -/
noncomputable def uvLinearConstant (cK : ℝ) : ℝ :=
  1 + (3 / 2 : ℝ) * Real.exp 1 * (2 * cK + 3)

lemma exp_sub_one_le_exp_one_mul {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Real.exp t - 1 ≤ Real.exp 1 * t := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
  have he : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  rw [he] at h
  have hm := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h1) h0
  nlinarith

/-- Tail bound for the actual transformed coefficient, including rotation
of the remainder and restriction to the physical half-line. -/
theorem uv_transformed_tail_bound {d : UVKernelData} {xMin cK a x : ℝ}
    (h : UVHypotheses d xMin cK) (ha : xMin ≤ a) (hx : a ≤ x)
    (hsmall : ∀ u ∈ Ici a, ‖d.P u‖ ≤ (1 / 2 : ℝ))
    (hr : AEStronglyMeasurable d.KremRot (volume.restrict (Ici a)))
    (hm : AEStronglyMeasurable
      (fun u => nearIdentityGenerator (d.P u) (d.KoscRot u) (d.KremRot u))
      (volume.restrict (Ici a))) :
    (∫ u in Ioi x, ‖nearIdentityGenerator (d.P u) (d.KoscRot u) (d.KremRot u)‖) ≤
      (2 * cK + 3) * (d.epsOsc x + d.epsRem x) := by
  have hxMin := ha.trans hx
  have hri := uv_rotated_remainder_integrable h hxMin
    (hr.mono_set (Ici_subset_Ici.mpr hx))
  have hrem := h.remIntegrable.mono_set (Ici_subset_Ici.mpr hxMin)
  have hrt : (∫ u in Ici x, ‖d.KremRot u‖) ≤ d.epsRem x := by
    apply le_trans _ (h.remTailBound x hxMin)
    apply integral_mono_ae hri.norm hrem.norm
    filter_upwards with u
    exact rotateKernel_opNorm_le (d.theta u) (d.Krem u)
  have hb := nearIdentity_generator_tail_bound
    (fun u (hu : u ∈ Ici x) => hsmall u (hx.trans hu))
    (fun u (hu : u ∈ Ici x) => h.multiplierEnvelope u (hxMin.trans hu))
    (h.multiplierIntegrable.mono_set (Ici_subset_Ici.mpr hxMin)) hri
    (hm.mono_set (Ici_subset_Ici.mpr hx))
    (h.multiplierTail x hxMin) hrt
  rw [integral_Ici_eq_integral_Ioi] at hb
  apply hb.trans
  nlinarith [h.epsOsc_nonneg x hxMin]

/-- Quantitative estimate for exactly the constructed function, not another
existentially supplied fundamental matrix. -/
theorem uv_canonical_linear_bound {d : UVKernelData} {xMin cK a x : ℝ}
    (h : UVHypotheses d xMin cK) (ha : xMin ≤ a) (hx : a ≤ x)
    (hsmall : ∀ u ∈ Ici a, ‖d.P u‖ ≤ (1 / 2 : ℝ))
    (hr : AEStronglyMeasurable d.KremRot (volume.restrict (Ici a)))
    (hm : AEStronglyMeasurable
      (fun u => nearIdentityGenerator (d.P u) (d.KoscRot u) (d.KremRot u))
      (volume.restrict (Ici a)))
    (htail : (2 * cK + 3) * (d.epsOsc x + d.epsRem x) ≤ 1) :
    let hL := uv_transformed_generator_integrable h ha hsmall hr hm
    ‖dressedFundamental a d.P d.KoscRot d.KremRot hL x - 1‖ ≤
      uvLinearConstant cK * (d.epsOsc x + d.epsRem x) := by
  dsimp only
  let hL := uv_transformed_generator_integrable h ha hsmall hr hm
  let t := ∫ u in Ioi x, ‖nearIdentityGenerator (d.P u) (d.KoscRot u) (d.KremRot u)‖
  have ht0 : 0 ≤ t := integral_nonneg (fun _ => norm_nonneg _)
  have htb := uv_transformed_tail_bound h ha hx hsmall hr hm
  have he := exp_sub_one_le_exp_one_mul ht0 (htb.trans htail)
  have hlin : Real.exp t - 1 ≤ Real.exp 1 * ((2*cK+3)*(d.epsOsc x+d.epsRem x)) :=
    he.trans (mul_le_mul_of_nonneg_left htb (Real.exp_pos 1).le)
  have hprod := mul_le_mul (show 1 + ‖d.P x‖ ≤ (3/2:ℝ) by linarith [hsmall x hx])
    hlin (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht0)) (by norm_num : (0:ℝ) ≤ 3/2)
  have hb := dressedFundamental_tail_bound a d.P d.KoscRot d.KremRot hL hx
  have hp := h.oscillatoryPrimitiveBound x (ha.trans hx)
  have ho := h.epsRem_nonneg x (ha.trans hx)
  dsimp [uvLinearConstant]
  change ‖dressedFundamental a d.P d.KoscRot d.KremRot hL x - 1‖ ≤ _
  change ‖dressedFundamental a d.P d.KoscRot d.KremRot hL x - 1‖ ≤
    ‖d.P x‖ + (1 + ‖d.P x‖) * (Real.exp t - 1) at hb
  nlinarith

/-- One and the same canonical F carries existence, ODE, symplecticity and
both forward/inverse quantitative estimates. Integrability is derived here. -/
theorem uv_canonical_quantitative_construction {d : UVKernelData} {xMin cK a : ℝ}
    (h : UVHypotheses d xMin cK) (ha : xMin ≤ a)
    (hsmall : ∀ x ∈ Ici a, ‖d.P x‖ ≤ (1 / 2 : ℝ))
    (hr : AEStronglyMeasurable d.KremRot (volume.restrict (Ici a)))
    (hm : AEStronglyMeasurable
      (fun x => nearIdentityGenerator (d.P x) (d.KoscRot x) (d.KremRot x))
      (volume.restrict (Ici a)))
    (hco : ContinuousOn d.KoscRot (Ioi xMin))
    (hcL : ContinuousOn
      (fun x => nearIdentityGenerator (d.P x) (d.KoscRot x) (d.KremRot x)) (Ioi a))
    (hK : ∀ x ∈ Ioi a, (d.KoscRot x + d.KremRot x).transpose * omega4 +
      omega4 * (d.KoscRot x + d.KremRot x) = 0) :
    let hL := uv_transformed_generator_integrable h ha hsmall hr hm
    let F := dressedFundamental a d.P d.KoscRot d.KremRot hL
    Tendsto F atTop (𝓝 (1 : Mat4)) ∧
    (∀ x ∈ Ioi a, HasDerivAt F ((d.KoscRot x + d.KremRot x) * F x) x) ∧
    (∀ x ∈ Ioi a, IsPaperSymplectic (F x)) ∧
    (∃ b ≥ a, ∀ x ≥ b,
      ‖F x - 1‖ ≤ uvLinearConstant cK * (d.epsOsc x + d.epsRem x) ∧
      ‖(F x)⁻¹ - 1‖ ≤ uvLinearConstant cK * (d.epsOsc x + d.epsRem x)) := by
  dsimp only
  let hL := uv_transformed_generator_integrable h ha hsmall hr hm
  let F := dressedFundamental a d.P d.KoscRot d.KremRot hL
  have hdP : ∀ x ∈ Ioi a, HasDerivAt d.P (-d.KoscRot x) x := by
    intro x hx
    exact oscillatoryPrimitive_derivative_on_domain h hco (ha.trans_lt hx)
  have hs : ∀ x ∈ Ioi a, IsPaperSymplectic (F x) :=
    dressedFundamental_symplectic a d.P d.KoscRot d.KremRot hL hcL
      (fun x (hx : x ∈ Ioi a) => hsmall x (Ioi_subset_Ici_self hx)) hdP (oscillatoryPrimitive_tendsto_zero h) hK
  refine ⟨dressedFundamental_tendsto a d.P d.KoscRot d.KremRot hL
    (oscillatoryPrimitive_tendsto_zero h), ?_, hs, ?_⟩
  · intro x hx
    exact dressedFundamental_hasDerivAt a d.P d.KoscRot d.KremRot hL hcL hx
      (hsmall x (Ioi_subset_Ici_self hx)) (hdP x hx)
  · have ht : Tendsto (fun x => (2*cK+3)*(d.epsOsc x+d.epsRem x)) atTop (𝓝 (0:ℝ)) := by
      simpa using (h.epsOsc_tends.add h.epsRem_tends).const_mul (2*cK+3)
    obtain ⟨b, hb⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
    refine ⟨max b (a+1), by linarith [le_max_right b (a+1)], ?_⟩
    intro x hx
    have hxa : a < x := by linarith [le_max_right b (a+1)]
    have hxb := (le_max_left b (a+1)).trans hx
    have hf := uv_canonical_linear_bound h ha hxa.le hsmall hr hm (hb x hxb).le
    exact ⟨hf, by rw [paperSymplectic_inverse_error_norm (hs x hxa)]; exact hf⟩

/-- The explicit construction does not depend on where the admissible
near-identity tail was cut. No extension of near-identity smallness is used. -/
theorem dressedFundamental_cutoff_independent
    (a b : ℝ) (P Ko Kr : ℝ → Mat4)
    (ha : IntegrableOn (fun x => nearIdentityGenerator (P x) (Ko x) (Kr x)) (Ioi a))
    (hb : IntegrableOn (fun x => nearIdentityGenerator (P x) (Ko x) (Kr x)) (Ioi b))
    (hca : ContinuousOn (fun x => nearIdentityGenerator (P x) (Ko x) (Kr x)) (Ioi a))
    (hcb : ContinuousOn (fun x => nearIdentityGenerator (P x) (Ko x) (Kr x)) (Ioi b))
    (hpa : ∀ x ∈ Ioi a, ‖P x‖ ≤ (1/2:ℝ))
    (hpb : ∀ x ∈ Ioi b, ‖P x‖ ≤ (1/2:ℝ))
    (hda : ∀ x ∈ Ioi a, HasDerivAt P (-Ko x) x)
    (hdb : ∀ x ∈ Ioi b, HasDerivAt P (-Ko x) x)
    (ht : Tendsto P atTop (𝓝 (0:Mat4)))
    (hK : ∀ x ∈ Ioi a, (Ko x+Kr x).transpose*omega4+omega4*(Ko x+Kr x)=0) :
    ∀ x ∈ Ioi (max a b),
      dressedFundamental a P Ko Kr ha x = dressedFundamental b P Ko Kr hb x := by
  apply normalized_fundamental_unique
    (K := fun x => Ko x+Kr x)
  · intro x hx
    exact dressedFundamental_hasDerivAt a P Ko Kr ha hca hx (hpa x hx) (hda x hx)
  · intro x hx
    exact dressedFundamental_hasDerivAt b P Ko Kr hb hcb hx (hpb x hx) (hdb x hx)
  · exact hK
  · exact dressedFundamental_tendsto a P Ko Kr ha ht
  · exact dressedFundamental_tendsto b P Ko Kr hb ht

end Mukanov

/-! ## Persistent/UVRotations -/
namespace Mukanov
open Filter Topology Set
open scoped Matrix.Norms.L2Operator

theorem bsRotation4_scalar_form (t : ℝ) :
    bsRotation4 t = Real.cos t • (1:Mat4) + Real.sin t • BS4.kBS4 := by
  ext i j
  rcases i with ⟨im,iq⟩; rcases j with ⟨jm,jq⟩
  fin_cases im <;> fin_cases iq <;> fin_cases jm <;> fin_cases jq <;>
    simp [bsRotation4, BS4.toMat4, BS4.rotation, BS4.modeMatrix, BS4.kBS4, BS4.kBS]

theorem kBS4_mul_self : BS4.kBS4 * BS4.kBS4 = -(1:Mat4) := by
  ext i j
  rcases i with ⟨im,iq⟩; rcases j with ⟨jm,jq⟩
  fin_cases im <;> fin_cases iq <;> fin_cases jm <;> fin_cases jq <;>
    norm_num [BS4.toMat4, BS4.modeMatrix, BS4.kBS4, BS4.kBS,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem kBS4_commutes_omega : BS4.kBS4 * omega4 = omega4 * BS4.kBS4 := by
  ext i j
  rcases i with ⟨im,iq⟩; rcases j with ⟨jm,jq⟩
  fin_cases im <;> fin_cases iq <;> fin_cases jm <;> fin_cases jq <;>
    norm_num [BS4.toMat4, BS4.modeMatrix, BS4.kBS4, BS4.kBS, omega4, Mat2.omega,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

@[simp] theorem bsRotation4_transpose (t : ℝ) : (bsRotation4 t).transpose = bsRotation4 (-t) := by
  unfold bsRotation4
  rw [← BS4.toMat4_transpose, BS4.rotation_transpose]

@[simp] theorem bsRotation4_mul_neg (t : ℝ) : bsRotation4 t * bsRotation4 (-t) = 1 := by
  unfold bsRotation4
  rw [← BS4.toMat4_mul, ← BS4.rotation_add]
  simp

@[simp] theorem bsRotation4_inv (t : ℝ) : (bsRotation4 t)⁻¹ = bsRotation4 (-t) := by
  exact Matrix.inv_eq_right_inv (bsRotation4_mul_neg t)

theorem bsRotation4_symplectic (t : ℝ) : IsPaperSymplectic (bsRotation4 t) := by
  have hc : bsRotation4 t * omega4 = omega4 * bsRotation4 t := by
    rw [bsRotation4_scalar_form]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      one_mul, mul_one, kBS4_commutes_omega]
  change bsRotation4 t * omega4 * (bsRotation4 t).transpose = omega4
  rw [hc, mul_assoc, bsRotation4_transpose, bsRotation4_mul_neg, mul_one]

theorem bsRotation4_hasDerivAt (t : ℝ) :
    HasDerivAt bsRotation4 (BS4.kBS4 * bsRotation4 t) t := by
  have h := ((Real.hasDerivAt_cos t).smul_const (1:Mat4)).add
    ((Real.hasDerivAt_sin t).smul_const BS4.kBS4)
  have hf : (fun u => Real.cos u • (1:Mat4) + Real.sin u • BS4.kBS4) = bsRotation4 :=
    funext (fun u => (bsRotation4_scalar_form u).symm)
  have hd : (-Real.sin t) • (1:Mat4) + Real.cos t • BS4.kBS4 = BS4.kBS4 * bsRotation4 t := by
    rw [bsRotation4_scalar_form]
    simp only [Matrix.mul_add, Matrix.mul_smul, mul_one, kBS4_mul_self]
    module
  change HasDerivAt (fun u : ℝ => Real.cos u • (1:Mat4) + Real.sin u • BS4.kBS4)
    ((-Real.sin t) • (1:Mat4) + Real.cos t • BS4.kBS4) t at h
  rw [hf, hd] at h
  exact h

/-- The manuscript free generator is -omega4: this is a local rotation,
not a beam-splitter rotation between the two physical modes. -/
noncomputable def freeRotation4 (t : ℝ) : Mat4 :=
  Real.cos t • (1:Mat4) - Real.sin t • omega4

theorem freeRotation4_transpose (t : ℝ) :
    (freeRotation4 t).transpose = Real.cos t • (1:Mat4) + Real.sin t • omega4 := by
  simp [freeRotation4, Matrix.transpose_sub, omega4_transpose]

theorem freeRotation4_orthogonal (t : ℝ) : (freeRotation4 t).transpose * freeRotation4 t = 1 := by
  rw [freeRotation4_transpose]
  unfold freeRotation4
  calc
    _ = (Real.cos t ^ 2 + Real.sin t ^ 2) • (1:Mat4) := by
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        one_mul, mul_one, omega4_mul_self]
      module
    _ = 1 := by rw [Real.cos_sq_add_sin_sq]; simp

theorem freeRotation4_symplectic (t : ℝ) : IsPaperSymplectic (freeRotation4 t) := by
  have hc : freeRotation4 t * omega4 = omega4 * freeRotation4 t := by
    simp only [freeRotation4, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, one_mul, mul_one]
  change freeRotation4 t * omega4 * (freeRotation4 t).transpose = omega4
  rw [hc, mul_assoc, mul_eq_one_comm.mp (freeRotation4_orthogonal t), mul_one]

theorem freeRotation4_hasDerivAt (t : ℝ) :
    HasDerivAt freeRotation4 (-omega4 * freeRotation4 t) t := by
  have h := ((Real.hasDerivAt_cos t).smul_const (1:Mat4)).sub
    ((Real.hasDerivAt_sin t).smul_const omega4)
  have hd : (-Real.sin t) • (1:Mat4) - Real.cos t • omega4 = -omega4 * freeRotation4 t := by
    simp only [freeRotation4, Matrix.mul_sub, Matrix.mul_smul, mul_one, neg_mul, omega4_mul_self]
    module
  rw [hd] at h
  exact h

end Mukanov

/-! ## Persistent/UVRawFrame -/
namespace Mukanov
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable def UVKernelData.freeFrame (d : UVKernelData) (x : ℝ) : Mat4 :=
  freeRotation4 (x - d.xStar)

noncomputable def UVKernelData.rawFrame (d : UVKernelData) (x : ℝ) : Mat4 :=
  d.freeFrame x * bsRotation4 (d.theta x)

/-- Undo precisely the interaction-picture conjugation in the manuscript. -/
noncomputable def UVKernelData.rawGenerator (d : UVKernelData) (x : ℝ) : Mat4 :=
  -omega4 + d.freeFrame x * d.Gtilde x * (d.freeFrame x).transpose

theorem uv_freeFrame_hasDerivAt (d : UVKernelData) (x : ℝ) :
    HasDerivAt d.freeFrame (-omega4 * d.freeFrame x) x := by
  have hshift : HasDerivAt (fun u : ℝ => u-d.xStar) (1:ℝ) x :=
    (hasDerivAt_id x).sub_const d.xStar
  have h := (freeRotation4_hasDerivAt (x-d.xStar)).scomp x hshift
  change HasDerivAt (freeRotation4 ∘ (fun u : ℝ => u-d.xStar))
    (-omega4 * freeRotation4 (x-d.xStar)) x
  rw [one_smul] at h
  exact h

theorem uv_rawFrame_orthogonal (d : UVKernelData) (x : ℝ) :
    (d.rawFrame x).transpose * d.rawFrame x = 1 := by
  unfold UVKernelData.rawFrame
  rw [Matrix.transpose_mul]
  calc
    _ = (bsRotation4 (d.theta x)).transpose *
        ((d.freeFrame x).transpose * d.freeFrame x) * bsRotation4 (d.theta x) := by noncomm_ring
    _ = 1 := by
      have hu : (d.freeFrame x).transpose*d.freeFrame x=1 := freeRotation4_orthogonal (x-d.xStar)
      rw [hu, Matrix.mul_one]
      exact BS4.rotation4_orthogonal (d.theta x)

theorem uv_rawFrame_symplectic (d : UVKernelData) (x : ℝ) :
    IsPaperSymplectic (d.rawFrame x) :=
  paperSymplectic_mul (freeRotation4_symplectic (x-d.xStar)) (bsRotation4_symplectic (d.theta x))

/-- Cancellation follows from the actual rotated kernels. -/
theorem uv_rotation_kernel_cancellation (d : UVKernelData) (x : ℝ) :
    bsRotation4 (d.theta x) * (d.KoscRot x + d.KremRot x) =
      ((1/x) • d.Kosc x + d.Krem x) * bsRotation4 (d.theta x) := by
  simp only [UVKernelData.KoscRot, UVKernelData.KremRot, rotateKernel,
    Matrix.mul_add, Matrix.add_mul]
  simp only [← mul_assoc, bsRotation4_mul_neg, one_mul]

/-- The requested frame-derivative identity is derived from explicit rotations,
phase differentiation and the interaction-generator decomposition. -/
theorem uv_rawFrame_hasDerivAt {d : UVKernelData} {xMin cK x : ℝ}
    (h : UVHypotheses d xMin cK)
    (hc : ContinuousOn (fun u => d.r u / u) (Ioi xMin)) (hx : xMin < x) :
    HasDerivAt d.rawFrame
      (d.rawGenerator x * d.rawFrame x - d.rawFrame x * (d.KoscRot x+d.KremRot x)) x := by
  have hb0 := (bsRotation4_hasDerivAt (d.theta x)).scomp x
    (dressingAngle_derivative_on_domain h hc hx)
  have hb : HasDerivAt (fun u => bsRotation4 (d.theta u))
      ((d.r x/(2*x)) • BS4.kBS4 * bsRotation4 (d.theta x)) x := by
    simpa only [Function.comp_def, Matrix.smul_mul] using hb0
  have hd := (uv_freeFrame_hasDerivAt d x).mul hb
  have hu : (d.freeFrame x).transpose * d.freeFrame x = 1 :=
    freeRotation4_orthogonal (x-d.xStar)
  have he : (-omega4 * d.freeFrame x) * bsRotation4 (d.theta x) +
      d.freeFrame x * ((d.r x/(2*x)) • BS4.kBS4 * bsRotation4 (d.theta x)) =
      d.rawGenerator x * d.rawFrame x - d.rawFrame x * (d.KoscRot x+d.KremRot x) := by
    unfold UVKernelData.rawGenerator UVKernelData.rawFrame
    have hg :
        (-omega4 + d.freeFrame x * d.Gtilde x * (d.freeFrame x).transpose) *
          (d.freeFrame x * bsRotation4 (d.theta x)) =
        -omega4 * d.freeFrame x * bsRotation4 (d.theta x) +
          d.freeFrame x * d.Gtilde x * bsRotation4 (d.theta x) := by
      rw [Matrix.add_mul]
      simp only [mul_assoc]
      rw [← mul_assoc (d.freeFrame x).transpose, hu, one_mul]
    rw [hg]
    rw [mul_assoc (d.freeFrame x) (bsRotation4 (d.theta x)), uv_rotation_kernel_cancellation]
    rw [h.decomposition x hx.le]
    noncomm_ring
  change HasDerivAt (d.freeFrame * (fun u => bsRotation4 (d.theta u))) _ x
  rw [he] at hd
  exact hd

/-- The reconstructed raw generator is the original one whenever Gtilde is
formed by the manuscript interaction-picture definition. This is not an ODE premise. -/
theorem uv_rawGenerator_eq_of_interaction_definition (d : UVKernelData) (x : ℝ) (G : Mat4)
    (hdef : d.Gtilde x = (d.freeFrame x).transpose * (G + omega4) * d.freeFrame x) :
    d.rawGenerator x = G := by
  have hu : d.freeFrame x * (d.freeFrame x).transpose = 1 :=
    mul_eq_one_comm.mp (freeRotation4_orthogonal (x-d.xStar))
  unfold UVKernelData.rawGenerator
  rw [hdef]
  have he : d.freeFrame x * ((d.freeFrame x).transpose * (G+omega4) * d.freeFrame x) *
      (d.freeFrame x).transpose = G+omega4 := by
    calc
      _ = (d.freeFrame x * (d.freeFrame x).transpose) * (G+omega4) *
          (d.freeFrame x * (d.freeFrame x).transpose) := by noncomm_ring
      _ = _ := by rw [hu]; simp
  rw [he]; abel

/-- Physical-frame ODE for the same supplied dressed solution. In applications
F is the canonical construction, whose derivative and bounds are already proved. -/
theorem uv_restoredFundamental_hasDerivAt {d : UVKernelData} {F : ℝ → Mat4} {xMin cK x : ℝ}
    (h : UVHypotheses d xMin cK)
    (hc : ContinuousOn (fun u => d.r u / u) (Ioi xMin)) (hx : xMin < x)
    (hF : HasDerivAt F ((d.KoscRot x+d.KremRot x)*F x) x) :
    HasDerivAt (restoredFundamental d.rawFrame F)
      (d.rawGenerator x * restoredFundamental d.rawFrame F x) x :=
  restoredFundamental_hasDerivAt (U := d.rawFrame) (F := F) (G := d.rawGenerator)
    (K := fun u => d.KoscRot u+d.KremRot u) (uv_rawFrame_hasDerivAt h hc hx) hF

end Mukanov

/-! ## Persistent/UVRawState -/
namespace Mukanov
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- The state estimate is assembled from a quantified estimate for the SAME F.
This helper does not assert that a separately supplied F was constructed. -/
theorem raw_state_bound_of_normalized_tail
    (d : UVKernelData) {F : ℝ → Mat4} {xMin cK a C0 : ℝ}
    (h : UVHypotheses d xMin cK) (hC0 : 0 ≤ C0)
    (hF : Tendsto F atTop (𝓝 (1:Mat4)))
    (hs : ∀ x ∈ Ioi a, IsPaperSymplectic (F x))
    (hb : ∃ b ≥ a, ∀ t ≥ b, ‖F t-1‖ ≤ C0*(d.epsOsc t+d.epsRem t))
    (Sigma : ℝ → Mat4) (eps : ℝ → ℝ)
    (hIn : ∀ t ≥ xMin, ‖Sigma t-(1/2:ℝ) • (1:Mat4)‖ ≤ eps t)
    (hEps : Tendsto eps atTop (𝓝 0)) (x : ℝ) :
    ∃ C b : ℝ, 0 ≤ C ∧ a < b ∧
      (∀ t ≥ b, ‖restoredFlow d.rawFrame F x t * Sigma t *
        (restoredFlow d.rawFrame F x t).transpose -
        symplecticVacuumCovariance (restoredFundamental d.rawFrame F x)‖ ≤
        C*(d.epsUV t+eps t)) ∧
      Tendsto (fun t => restoredFlow d.rawFrame F x t * Sigma t *
        (restoredFlow d.rawFrame F x t).transpose) atTop
        (𝓝 (symplecticVacuumCovariance (restoredFundamental d.rawFrame F x))) := by
  obtain ⟨b0, hb0, hbound⟩ := hb
  have ht : Tendsto (fun t => ‖F t-1‖) atTop (𝓝 (0:ℝ)) := by
    have hh : Tendsto (fun t => F t-(1:Mat4)) atTop (𝓝 (0:Mat4)) := by
      simpa using hF.sub (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1:Mat4)) atTop (𝓝 (1:Mat4)))
    simpa using hh.norm
  obtain ⟨b1,hb1⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  let b := max (max b0 b1) (max xMin (a+1))
  let C := ‖restoredFundamental d.rawFrame F x‖^2*((3/2:ℝ)*C0+4)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hba : a < b := by
    have : a+1 ≤ b := (le_max_right xMin (a+1)).trans (le_max_right _ _)
    linarith
  have hfinal : ∀ t ≥ b, ‖restoredFlow d.rawFrame F x t * Sigma t *
      (restoredFlow d.rawFrame F x t).transpose -
      symplecticVacuumCovariance (restoredFundamental d.rawFrame F x)‖ ≤ C*(d.epsUV t+eps t) := by
    intro t ht
    have ht0 : b0 ≤ t := ((le_max_left b0 b1).trans (le_max_left _ _)).trans ht
    have ht1 : b1 ≤ t := ((le_max_right b0 b1).trans (le_max_left _ _)).trans ht
    have htmin : xMin ≤ t := ((le_max_left xMin (a+1)).trans (le_max_right _ _)).trans ht
    have hta : a < t := hba.trans_le ht
    have hUV : 0 ≤ d.epsUV t := add_nonneg
      (add_nonneg (h.epsOsc_nonneg t htmin) (h.epsRem_nonneg t htmin)) (h.epsTurn_nonneg t htmin)
    have hi : 0 ≤ eps t := (norm_nonneg _).trans (hIn t htmin)
    have hd : ‖F t-1‖ ≤ C0*d.epsUV t := by
      apply (hbound t ht0).trans
      apply mul_le_mul_of_nonneg_left _ hC0
      exact le_add_of_nonneg_right (h.epsTurn_nonneg t htmin)
    apply (restoredFlow_covariance_linear_bound d.rawFrame F x t (Sigma t)
      (uv_rawFrame_orthogonal d t) (hs t hta) (hb1 t ht1).le (hIn t htmin)).trans
    change _ ≤ (‖restoredFundamental d.rawFrame F x‖^2 * ((3/2:ℝ)*C0+4))*(d.epsUV t+eps t)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    nlinarith [mul_nonneg hC0 hi]
  refine ⟨C,b,hC,hba,hfinal,?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he : Tendsto (fun t => C*(d.epsUV t+eps t)) atTop (𝓝 (0:ℝ)) := by
    simpa using ((uvError_tends_zero h).add hEps).const_mul C
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ he
  filter_upwards [eventually_ge_atTop b] with t ht
  exact hfinal t ht

/-- Concrete canonical construction, raw-frame ODE and quantitative state
convergence. The limit is built in the original rescaled quadratures.
The scope is x>a; earlier-time continuation and the channel bound remain separate. -/
theorem uv_canonical_raw_state {d : UVKernelData} {xMin cK a : ℝ}
    (h : UVHypotheses d xMin cK) (ha : xMin ≤ a)
    (hsmall : ∀ x ∈ Ici a, ‖d.P x‖ ≤ (1/2:ℝ))
    (hr : AEStronglyMeasurable d.KremRot (volume.restrict (Ici a)))
    (hm : AEStronglyMeasurable
      (fun x => nearIdentityGenerator (d.P x) (d.KoscRot x) (d.KremRot x))
      (volume.restrict (Ici a)))
    (hco : ContinuousOn d.KoscRot (Ioi xMin))
    (hcL : ContinuousOn
      (fun x => nearIdentityGenerator (d.P x) (d.KoscRot x) (d.KremRot x)) (Ioi a))
    (hK : ∀ x ∈ Ioi a, (d.KoscRot x+d.KremRot x).transpose*omega4+
      omega4*(d.KoscRot x+d.KremRot x)=0)
    (hTheta : ContinuousOn (fun u => d.r u / u) (Ioi xMin))
    (Sigma : ℝ → Mat4) (eps : ℝ → ℝ)
    (hIn : ∀ t ≥ xMin, ‖Sigma t-(1/2:ℝ) • (1:Mat4)‖ ≤ eps t)
    (hEps : Tendsto eps atTop (𝓝 0)) :
    let hL := uv_transformed_generator_integrable h ha hsmall hr hm
    let F := dressedFundamental a d.P d.KoscRot d.KremRot hL
    (∀ x ∈ Ioi a, HasDerivAt (restoredFundamental d.rawFrame F)
      (d.rawGenerator x * restoredFundamental d.rawFrame F x) x) ∧
    (∀ x ∈ Ioi a, (covariance4Uncertainty
      (symplecticVacuumCovariance (restoredFundamental d.rawFrame F x))).PosSemidef) ∧
    (∀ x ∈ Ioi a, ∃ C b : ℝ, 0 ≤ C ∧ a < b ∧
      (∀ t ≥ b, ‖restoredFlow d.rawFrame F x t * Sigma t *
        (restoredFlow d.rawFrame F x t).transpose -
        symplecticVacuumCovariance (restoredFundamental d.rawFrame F x)‖ ≤ C*(d.epsUV t+eps t)) ∧
      Tendsto (fun t => restoredFlow d.rawFrame F x t * Sigma t *
        (restoredFlow d.rawFrame F x t).transpose) atTop
        (𝓝 (symplecticVacuumCovariance (restoredFundamental d.rawFrame F x)))) := by
  dsimp only
  obtain ⟨ht,hd,hs,hb⟩ := uv_canonical_quantitative_construction h ha hsmall hr hm hco hcL hK
  refine ⟨?_,?_,?_⟩
  · intro x hx
    exact uv_restoredFundamental_hasDerivAt h hTheta (ha.trans_lt hx) (hd x hx)
  · intro x hx
    exact restoredLimit_uncertainty (uv_rawFrame_symplectic d x) (hs x hx)
  · intro x _hx
    have hC : 0 ≤ uvLinearConstant cK := by
      unfold uvLinearConstant
      have := h.cK_nonneg
      positivity
    apply raw_state_bound_of_normalized_tail d h hC ht hs _ Sigma eps hIn hEps x
    obtain ⟨b,hba,hbb⟩ := hb
    exact ⟨b,hba,fun t ht => (hbb t ht).1⟩

end Mukanov

/-! ## Symplectic/LocalEvolution -/
namespace Mukanov
open Set Filter Topology
open scoped Matrix.Norms.L2Operator

/-- Local inverse differentiation on any open domain. -/
theorem symplectic_inverse_hasDerivAt_on_open {F K : ℝ → Mat4} {s : Set ℝ} {x : ℝ}
    (ho : IsOpen s) (hs : ∀ y ∈ s, IsPaperSymplectic (F y)) (hx : x ∈ s)
    (hF : HasDerivAt F (K x * F x) x)
    (hK : (K x).transpose * omega4 + omega4 * K x = 0) :
    HasDerivAt (fun y => (F y)⁻¹) (-((F x)⁻¹ * K x)) x := by
  have ht : HasDerivAt (fun y => (F y).transpose) (K x * F x).transpose x := by
    simpa only [Function.comp_def, transpose4CLM_apply] using
      transpose4CLM.hasFDerivAt.comp_hasDerivAt x hF
  have hj := (ht.const_mul (-omega4)).mul_const omega4
  have hk : (K x).transpose * omega4 = -(omega4 * K x) := eq_neg_of_add_eq_zero_left hK
  have he : -omega4 * (K x * F x).transpose * omega4 = -((F x)⁻¹ * K x) := by
    rw [Matrix.transpose_mul]
    calc
      _ = (-omega4 * (F x).transpose) * ((K x).transpose * omega4) := by noncomm_ring
      _ = -((-omega4 * (F x).transpose * omega4) * K x) := by rw [hk]; noncomm_ring
      _ = _ := by rw [← paperSymplectic_inverse_formula (hs x hx)]
  rw [he] at hj
  apply hj.congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hx] with y hy
  exact paperSymplectic_inverse_formula (hs y hy)

/-- Solutions agreeing at one interior point agree on an open convex domain. -/
theorem fundamental_solutions_eq_on_open {F G K : ℝ → Mat4} {s : Set ℝ} {y : ℝ}
    (ho : IsOpen s) (hc : Convex ℝ s)
    (hF : ∀ x ∈ s, HasDerivAt F (K x * F x) x)
    (hG : ∀ x ∈ s, HasDerivAt G (K x * G x) x)
    (hs : ∀ x ∈ s, IsPaperSymplectic (F x))
    (hK : ∀ x ∈ s, (K x).transpose * omega4 + omega4 * K x = 0)
    (hy : y ∈ s) (hi : G y = F y) : ∀ x ∈ s, G x = F x := by
  let J : ℝ → Mat4 := fun x => (F x)⁻¹ * G x
  have hd : ∀ x ∈ s, HasDerivAt J (0:Mat4) x := by
    intro x hx
    have hj := (symplectic_inverse_hasDerivAt_on_open ho hs hx (hF x hx) (hK x hx)).mul (hG x hx)
    have he : -((F x)⁻¹*K x)*G x+(F x)⁻¹*(K x*G x)=0 := by noncomm_ring
    change HasDerivAt ((fun x => (F x)⁻¹)*G) (0:Mat4) x
    rw [he] at hj
    exact hj
  intro x hx
  have he : J x = J y := ho.is_const_of_deriv_eq_zero hc.isPreconnected
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).deriv) hx hy
  have hjy : J y = 1 := by change (F y)⁻¹*G y=1; rw [hi,paperSymplectic_inv_mul (hs y hy)]
  rw [hjy] at he
  have hh := congrArg (fun A : Mat4 => F x * A) he
  change F x*((F x)⁻¹*G x)=F x*1 at hh
  rwa [← mul_assoc,paperSymplectic_mul_inv (hs x hx),one_mul,mul_one] at hh

theorem paperSymplectic_inverse {S : Mat4} (hS : IsPaperSymplectic S) : IsPaperSymplectic S⁻¹ := by
  change S⁻¹*omega4*(S⁻¹).transpose=omega4
  calc
    _ = S⁻¹*(S*omega4*S.transpose)*(S⁻¹).transpose := by rw [hS]
    _ = (S⁻¹*S)*omega4*(S⁻¹*S).transpose := by rw [Matrix.transpose_mul]; noncomm_ring
    _ = omega4 := by rw [paperSymplectic_inv_mul hS]; simp

end Mukanov

/-! ## Analysis/FiniteCoefficient -/
namespace Mukanov
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable def intervalClamp (a b t : ℝ) : ℝ := max a (min b t)
noncomputable def intervalPlateau (a b t : ℝ) : ℝ :=
  max 0 (min 1 (min (t-(a-1)) ((b+1)-t)))

theorem intervalClamp_mem {a b : ℝ} (hab : a ≤ b) (t : ℝ) : intervalClamp a b t ∈ Icc a b :=
  ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩

theorem intervalClamp_eq {a b t : ℝ} (ht : t ∈ Icc a b) : intervalClamp a b t = t := by
  simp [intervalClamp,min_eq_right ht.2,max_eq_right ht.1]

theorem intervalPlateau_eq_one {a b t : ℝ} (ht : t ∈ Icc a b) : intervalPlateau a b t = 1 := by
  have h1 : (1:ℝ) ≤ t-(a-1) := by linarith [ht.1]
  have h2 : (1:ℝ) ≤ (b+1)-t := by linarith [ht.2]
  simp only [intervalPlateau,min_eq_left (le_min h1 h2)]
  norm_num

theorem intervalPlateau_compactSupport (a b : ℝ) : HasCompactSupport (intervalPlateau a b) := by
  apply HasCompactSupport.intro (K := Icc (a-1) (b+1)) isCompact_Icc
  intro t ht
  apply max_eq_left
  by_cases hl : t < a-1
  · have hh := (min_le_right (1:ℝ) (min (t-(a-1)) ((b+1)-t))).trans (min_le_left _ _)
    linarith
  · have hr : b+1 < t := by
      by_contra hnot
      apply ht
      exact ⟨le_of_not_gt hl,le_of_not_gt hnot⟩
    have hh := (min_le_right (1:ℝ) (min (t-(a-1)) ((b+1)-t))).trans (min_le_right _ _)
    linarith

/-- This compact-support coefficient equals K on the full finite interval. -/
noncomputable def finiteCoefficient (a b : ℝ) (K : ℝ → Mat4) (t : ℝ) : Mat4 :=
  intervalPlateau a b t • K (intervalClamp a b t)

theorem finiteCoefficient_eq {a b t : ℝ} (K : ℝ → Mat4) (ht : t ∈ Icc a b) :
    finiteCoefficient a b K t = K t := by
  simp [finiteCoefficient,intervalClamp_eq ht,intervalPlateau_eq_one ht]

theorem finiteCoefficient_continuous {a b : ℝ} (hab : a ≤ b) {K : ℝ → Mat4}
    (hK : ContinuousOn K (Icc a b)) : Continuous (finiteCoefficient a b K) := by
  have hp : Continuous (intervalPlateau a b) := by unfold intervalPlateau; fun_prop
  have ht : Continuous (intervalClamp a b) := by unfold intervalClamp; fun_prop
  exact hp.smul (hK.comp_continuous ht (fun t => intervalClamp_mem hab t))

theorem finiteCoefficient_integrable {a b : ℝ} (hab : a ≤ b) {K : ℝ → Mat4}
    (hK : ContinuousOn K (Icc a b)) : Integrable (finiteCoefficient a b K) := by
  have hc := finiteCoefficient_continuous hab hK
  have hs : HasCompactSupport (finiteCoefficient a b K) :=
    (intervalPlateau_compactSupport a b).smul_right
  exact hc.integrable_of_hasCompactSupport hs

theorem finiteCoefficient_hamiltonian {a b : ℝ} (hab : a ≤ b) {K : ℝ → Mat4}
    (hK : ∀ t ∈ Icc a b, (K t).transpose*omega4+omega4*K t=0) (t : ℝ) :
    (finiteCoefficient a b K t).transpose*omega4+omega4*finiteCoefficient a b K t=0 := by
  simp only [finiteCoefficient, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    ← smul_add, hK _ (intervalClamp_mem hab t), smul_zero]

/-- Classical ODE satisfied by the already constructed global Volterra series. -/
theorem volterraSeries_hasDerivAt {L : ℝ → Mat4} (hL : Integrable L) (hc : Continuous L) (x : ℝ) :
    HasDerivAt (fun t => volterraSeries L hL t) (L x*volterraSeries L hL x) x := by
  let Z := volterraSeries L hL
  have hp := volterra_product_integrable hL Z
  have ht := integrable_matrix_tail_hasDerivAt hp
    ((hc.mul Z.continuous).continuousOn (s := Ioi (x-1))) (by linarith : x-1<x)
  have hd := (hasDerivAt_const x (1:Mat4)).sub ht
  have he : (fun y => (1:Mat4)-∫ u in Ioi y,L u*Z u) = (fun y => Z y) :=
    funext (fun y => (volterraSeries_equation L hL y).symm)
  change HasDerivAt (fun y => (1:Mat4)-∫ u in Ioi y,L u*Z u) (0- -(L x*Z x)) x at hd
  rw [he] at hd
  simpa only [neg_neg,zero_add,zero_sub] using hd

/-- Finite-interval propagation is constructed by reusing Volterra. -/
theorem finite_interval_fundamental {a b y : ℝ} (hab : a ≤ b) {K : ℝ → Mat4}
    (hc : ContinuousOn K (Icc a b))
    (hK : ∀ t ∈ Icc a b, (K t).transpose*omega4+omega4*K t=0) :
    ∃ H : ℝ → Mat4, Continuous H ∧ H y=1 ∧
      (∀ t ∈ Ioo a b,HasDerivAt H (K t*H t) t) ∧
      (∀ t,IsPaperSymplectic (H t)) := by
  let L := finiteCoefficient a b K
  have hL : Integrable L := finiteCoefficient_integrable hab hc
  have hLc : Continuous L := finiteCoefficient_continuous hab hc
  let Z := volterraSeries L hL
  have hd : ∀ t, HasDerivAt (fun u => Z u) (L t*Z t) t := volterraSeries_hasDerivAt hL hLc
  have ht : Tendsto (fun t => Z t) atTop (𝓝 (1:Mat4)) :=
    volterra_solution_tendsto_one hL Z (volterraSeries_equation L hL)
  have hs : ∀ t,IsPaperSymplectic (Z t) := by
    intro t
    exact normalized_fundamental_symplectic
      (fun u (_ : u ∈ Ioi (t-1)) => hd u)
      (fun u (_ : u ∈ Ioi (t-1)) => finiteCoefficient_hamiltonian hab hK u)
      ht t (show t ∈ Ioi (t-1) from by change t-1<t; linarith)
  let H := fun t => Z t*(Z y)⁻¹
  refine ⟨H,Z.continuous.mul continuous_const,paperSymplectic_mul_inv (hs y),?_,?_⟩
  · intro t ht
    have hh := (hd t).mul_const ((Z y)⁻¹)
    have he : L t=K t := finiteCoefficient_eq K ⟨ht.1.le,ht.2.le⟩
    simpa only [he,mul_assoc] using hh
  · intro t
    exact paperSymplectic_mul (hs t) (paperSymplectic_inverse (hs y))

end Mukanov

/-! ## Symplectic/FiniteExtension -/
namespace Mukanov
open Set Filter Topology
open scoped Matrix.Norms.L2Operator

/-- Extend a Hamiltonian fundamental matrix from a tail through a finite
interval, using constructed propagation and uniqueness on the overlap. -/
theorem hamiltonian_fundamental_extend {F K : ℝ → Mat4} {ell c a b : ℝ}
    (hlc : ell < c) (hca : c ≤ a) (hab : a < b)
    (hcK : ContinuousOn K (Ioi ell))
    (hK : ∀ x ∈ Ioi ell, (K x).transpose*omega4+omega4*K x=0)
    (hF : ∀ x ∈ Ioi a, HasDerivAt F (K x*F x) x)
    (hsF : ∀ x ∈ Ioi a, IsPaperSymplectic (F x)) :
    ∃ E : ℝ → Mat4,
      (∀ x ∈ Ioi c, HasDerivAt E (K x*E x) x) ∧
      (∀ x ∈ Ioi c, IsPaperSymplectic (E x)) ∧
      (∀ x ∈ Ioi a, E x=F x) := by
  have hsub : Icc c (b+1) ⊆ Ioi ell := fun _ hx => hlc.trans_le hx.1
  obtain ⟨H,_hHc,hHb,hHd,hHs⟩ := finite_interval_fundamental (y := b)
    (show c ≤ b+1 by linarith) (hcK.mono hsub) (fun x hx => hK x (hsub hx))
  let L : ℝ → Mat4 := fun x => H x*F b
  have hdL : ∀ x ∈ Ioo c (b+1), HasDerivAt L (K x*L x) x := by
    intro x hx
    simpa only [mul_assoc] using (hHd x hx).mul_const (F b)
  have hLF : ∀ x ∈ Ioo a (b+1), L x=F x := by
    apply fundamental_solutions_eq_on_open isOpen_Ioo (convex_Ioo a (b+1))
      (fun x hx => hF x hx.1)
      (fun x hx => hdL x ⟨hca.trans_lt hx.1,hx.2⟩)
      (fun x hx => hsF x hx.1)
      (fun x hx => hK x (hlc.trans_le (hca.trans hx.1.le)))
      (show b ∈ Ioo a (b+1) from ⟨hab,by linarith⟩)
    change H b*F b=F b
    rw [hHb,one_mul]
  let E : ℝ → Mat4 := fun x => if x<b then L x else F x
  have hdE : ∀ x ∈ Ioi c, HasDerivAt E (K x*E x) x := by
    intro x hx
    by_cases hxb : x<b
    · have hd := hdL x ⟨hx,by linarith⟩
      have he : E x=L x := if_pos hxb
      rw [he]
      apply hd.congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds hxb] with y hy
      exact if_pos hy
    · have hxa : a<x := hab.trans_le (le_of_not_gt hxb)
      have he : E x=F x := if_neg hxb
      rw [he]
      apply (hF x hxa).congr_of_eventuallyEq
      by_cases hxe : x=b
      · subst x
        filter_upwards [isOpen_Ioo.mem_nhds (show b ∈ Ioo a (b+1) from ⟨hab,by linarith⟩)] with y hy
        by_cases hyb : y<b
        · change (if y<b then L y else F y)=F y
          rw [if_pos hyb,hLF y hy]
        · exact if_neg hyb
      · have hbx : b<x := lt_of_le_of_ne (le_of_not_gt hxb) (Ne.symm hxe)
        filter_upwards [lt_mem_nhds hbx] with y hy
        exact if_neg (not_lt.mpr hy.le)
  refine ⟨E,hdE,?_,?_⟩
  · intro x _hx
    dsimp only [E]
    split_ifs
    · exact paperSymplectic_mul (hHs x) (hsF b hab)
    · exact hsF x (hab.trans_le (le_of_not_gt ‹¬x<b›))
  · intro x hx
    dsimp only [E]
    split_ifs with hxb
    · exact hLF x ⟨hx,by linarith⟩
    · rfl

end Mukanov

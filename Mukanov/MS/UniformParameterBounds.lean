import Mukanov.MS.UVHypotheses
import Mukanov.MS.KernelRegularity

/-! Explicit uniform envelopes for the actual constant-turn MS matrices.
The parameter bounds, not a solution norm, supply every analytic constant. -/
set_option maxHeartbeats 800000
namespace Mukanov
open Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator

lemma ms_free_norm : ‖freeMSGenerator‖ = 1 := by
  rw [freeMSGenerator_eq, norm_neg, opNorm_omega4]

private def msCouplingMatrix : Mat4 :=
  fromBlocks 0 (Mat2.ofEntries 1 0 0 0) (Mat2.ofEntries 0 0 0 (-1)) 0

lemma ms_inverse_scale_split (r : ℝ) :
    inverseScaleMSGenerator r = inverseScaleMSGenerator 0 + r • msCouplingMatrix := by
  ext i j
  rcases i with ⟨im,iq⟩; rcases j with ⟨jm,jq⟩
  fin_cases im <;> fin_cases iq <;> fin_cases jm <;> fin_cases jq <;>
    simp [inverseScaleMSGenerator,msCouplingMatrix,fromBlocks,Mat2.ofEntries]

lemma ms_inverse_scale_zero_norm : ‖inverseScaleMSGenerator 0‖ = 1 := by
  apply orthogonal4_opNorm
  ext i j
  rcases i with ⟨im,iq⟩; rcases j with ⟨jm,jq⟩
  fin_cases im <;> fin_cases iq <;> fin_cases jm <;> fin_cases jq <;>
    norm_num [inverseScaleMSGenerator,fromBlocks,Mat2.ofEntries,Matrix.mul_apply,
      Matrix.transpose_apply,Fintype.sum_prod_type,Fin.sum_univ_two]

lemma ms_coupling_norm_le_one : ‖msCouplingMatrix‖  ≤  1 := by
  let v : Phase → ℝ := fun i => if i=(0,1) ∨ i=(1,0) then 1 else 0
  have he : msCouplingMatrix.transpose*msCouplingMatrix=Matrix.diagonal v := by
    ext i j
    rcases i with ⟨im,iq⟩; rcases j with ⟨jm,jq⟩
    fin_cases im <;> fin_cases iq <;> fin_cases jm <;> fin_cases jq <;>
      norm_num [msCouplingMatrix,fromBlocks,Mat2.ofEntries,Matrix.mul_apply,
        Matrix.transpose_apply,Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.diagonal,v]
  have hv : ‖v‖  ≤  1 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr (by
    intro i; dsimp [v]; split_ifs <;> norm_num)
  have hh := Matrix.l2_opNorm_conjTranspose_mul_self msCouplingMatrix
  rw [real_conjTranspose4,he,Matrix.l2_opNorm_diagonal] at hh
  nlinarith [norm_nonneg msCouplingMatrix]

lemma ms_inverse_scale_norm (r : ℝ) : ‖inverseScaleMSGenerator r‖  ≤  1+|r| := by
  rw [ms_inverse_scale_split]
  have hh := norm_add_le (inverseScaleMSGenerator 0) (r • msCouplingMatrix)
  rw [ms_inverse_scale_zero_norm,norm_smul,Real.norm_eq_abs] at hh
  have hb := mul_le_mul_of_nonneg_left ms_coupling_norm_le_one (abs_nonneg r)
  linarith

lemma ms_unit_mass_norm : ‖massMSGenerator 1‖ = 1 := by
  let v : Phase → ℝ := fun i => if i=(1,0) then 1 else 0
  have he : (massMSGenerator 1).transpose*massMSGenerator 1=Matrix.diagonal v := by
    ext i j
    rcases i with ⟨im,iq⟩; rcases j with ⟨jm,jq⟩
    fin_cases im <;> fin_cases iq <;> fin_cases jm <;> fin_cases jq <;>
      norm_num [massMSGenerator,fromBlocks,Mat2.ofEntries,Matrix.mul_apply,
        Matrix.transpose_apply,Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.diagonal,v]
  have hv : ‖v‖ = 1 := by
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr (by
        intro i; dsimp [v]; split_ifs <;> norm_num)
    · simpa [v] using norm_le_pi_norm v (1,0)
  have hh := Matrix.l2_opNorm_conjTranspose_mul_self (massMSGenerator 1)
  rw [real_conjTranspose4,he,Matrix.l2_opNorm_diagonal,hv] at hh
  nlinarith [norm_nonneg (massMSGenerator 1)]

lemma ms_mass_norm (m2 : ℝ) : ‖massMSGenerator m2‖ = |m2| := by
  have he : massMSGenerator m2=m2 • massMSGenerator 1 := by
    ext i j
    rcases i with ⟨im,iq⟩; rcases j with ⟨jm,jq⟩
    fin_cases im <;> fin_cases iq <;> fin_cases jm <;> fin_cases jq <;>
      simp [massMSGenerator,fromBlocks,Mat2.ofEntries]
  rw [he,norm_smul,ms_unit_mass_norm,mul_one,Real.norm_eq_abs]

lemma ms_mode_tensor_bound (r : ℝ) (H : Mat2)
    (hH : H=msQuadratureZ ∨ H=msQuadratureQ) :
    ‖msModeTensor r H‖  ≤  1+|r|/2 := by
  let D : Mat4 := fromBlocks H 0 0 H
  let O : Mat4 := fromBlocks 0 H H 0
  have hD : D.transpose*D=1 := by
    rcases hH with rfl|rfl <;> ext i j <;>
      rcases i with ⟨im,iq⟩ <;> rcases j with ⟨jm,jq⟩ <;>
      fin_cases im <;> fin_cases iq <;> fin_cases jm <;> fin_cases jq <;>
      norm_num [D,fromBlocks,Mat2.ofEntries,msQuadratureZ,msQuadratureQ,
        Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_prod_type,Fin.sum_univ_two]
  have hO : O.transpose*O=1 := by
    rcases hH with rfl|rfl <;> ext i j <;>
      rcases i with ⟨im,iq⟩ <;> rcases j with ⟨jm,jq⟩ <;>
      fin_cases im <;> fin_cases iq <;> fin_cases jm <;> fin_cases jq <;>
      norm_num [O,fromBlocks,Mat2.ofEntries,msQuadratureZ,msQuadratureQ,
        Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_prod_type,Fin.sum_univ_two]
  have he : msModeTensor r H=D+(-r/2) • O := by
    ext i j
    rcases i with ⟨im,iq⟩; rcases j with ⟨jm,jq⟩
    fin_cases im <;> fin_cases jm <;> simp [D,O,msModeTensor,fromBlocks]
  rw [he]
  have hb := norm_add_le D ((-r/2) • O)
  simpa only [norm_smul,orthogonal4_opNorm hD,orthogonal4_opNorm hO,
    Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),mul_one] using hb

lemma ms_fast_uniform_bound (r : ℝ) : msFastConstant r  ≤  1+|r|/2 := by
  have hZ := ms_mode_tensor_bound r msQuadratureZ (Or.inl rfl)
  have hQ := ms_mode_tensor_bound r msQuadratureQ (Or.inr rfl)
  unfold msFastConstant
  linarith


/-- Enlarging the common multiplier constant changes no kernel or primitive. -/
theorem UVHypotheses.mono_cK {d : UVKernelData} {ell c C : ℝ}
    (h : UVHypotheses d ell c) (hc : c ≤ C) : UVHypotheses d ell C := by
  refine { h with cK_nonneg := h.cK_nonneg.trans hc, multiplierTail := ?_ }
  intro x hx
  exact (h.multiplierTail x hx).trans
    (mul_le_mul_of_nonneg_right hc (add_nonneg (h.epsOsc_nonneg x hx) (h.epsRem_nonneg x hx)))

noncomputable def msUniformFast (R : ℝ) : ℝ := 1+R/2
noncomputable def msUniformPrimitive (R : ℝ) : ℝ := msUniformFast R*(2+R)
noncomputable def msUniformMultiplier (R B ell : ℝ) : ℝ := 2*msUniformFast R+B/ell
noncomputable def msUniformError (R B : ℝ) : ℝ := msUniformPrimitive R+B

lemma ms_uniform_constants {r m2 R B ell : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hr : |r| ≤ R) (hm : |m2| ≤ B) (he : 0<ell) :
    msPrimitiveConstant r ≤ msUniformPrimitive R ∧
    msRemainderConstant m2 ≤ B ∧ msMultiplierConstant r m2 ell ≤ msUniformMultiplier R B ell := by
  have hF : msFastConstant r ≤ msUniformFast R := (ms_fast_uniform_bound r).trans (by
    unfold msUniformFast; linarith)
  have hP : msPrimitiveConstant r ≤ msUniformPrimitive R := by
    unfold msPrimitiveConstant msUniformPrimitive
    exact mul_le_mul hF (by linarith) (by positivity) (by unfold msUniformFast; positivity)
  have hmass : msRemainderConstant m2 ≤ B := by simpa only [msRemainderConstant,ms_mass_norm] using hm
  refine ⟨hP,hmass,?_⟩
  have hdiv := div_le_div_of_nonneg_right hmass he.le
  unfold msMultiplierConstant msUniformMultiplier
  linarith

lemma ms_uniform_multiplier_nonneg {R B ell : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (he : 0<ell) :
    0 ≤ msUniformMultiplier R B ell := by unfold msUniformMultiplier msUniformFast; positivity

lemma ms_uniform_error_nonneg {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) :
    0 ≤ msUniformError R B := by unfold msUniformError msUniformPrimitive msUniformFast; positivity

/-- Original UV data, one common cK, no supplied tail/primitive certificate. -/
theorem ms_uniform_uv_hypotheses {r m2 xStar ell R B : ℝ}
    (hr0 : r ≠ 0) (he : 0<ell) (hs : ell ≤ xStar) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hr : |r| ≤ R) (hm : |m2| ≤ B) :
    UVHypotheses (msUVData r m2 xStar ell) ell (msUniformMultiplier R B ell) :=
  (msUV_hypotheses hr0 he hs).mono_cK (ms_uniform_constants hR hB hr hm he).2.2

/-- The actual error functions share a concrete inverse-scale envelope. -/
theorem ms_uniform_uv_error {r m2 xStar ell R B t : ℝ}
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hr : |r| ≤ R) (hm : |m2| ≤ B) (he : 0<ell) (ht : 0<t) :
    (msUVData r m2 xStar ell).epsUV t ≤ msUniformError R B/t := by
  have hb := ms_uniform_constants hR hB hr hm he
  change msPrimitiveConstant r/t+msRemainderConstant m2/t+0 ≤ _
  rw [add_zero,← add_div]
  exact div_le_div_of_nonneg_right (add_le_add hb.1 hb.2.1) ht.le

/-- The manuscript mass convention is preserved before bounding the family. -/
theorem ms_physical_mass_bound {r b R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hr : |r| ≤ R) (hb : |b| ≤ M) : |b^2+r^2| ≤ M^2+R^2 := by
  rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  have hbr := pow_le_pow_left₀ (abs_nonneg b) hb 2
  have hrr := pow_le_pow_left₀ (abs_nonneg r) hr 2
  simpa only [sq_abs] using add_le_add hbr hrr

/-- Uniform norm of the literal raw source matrix on the positive half-line. -/
theorem ms_raw_uniform_norm {r m2 R B t : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hr : |r| ≤ R) (hm : |m2| ≤ B) (ht : 0<t) :
    ‖msGenerator t r m2‖ ≤ 1+(1+R)/t+B/t^2 := by
  have hinv : |1/t|=1/t := abs_of_nonneg (one_div_nonneg.mpr ht.le)
  have hinv2 : |1/t^2|=1/t^2 := abs_of_nonneg (one_div_nonneg.mpr (sq_nonneg t))
  calc
    ‖msGenerator t r m2‖ = ‖freeMSGenerator + (1/t) • inverseScaleMSGenerator r +
        (1/t^2) • massMSGenerator m2‖ := congrArg norm (msGenerator_decomposition ht.ne')
    _ ≤ ‖freeMSGenerator + (1/t) • inverseScaleMSGenerator r‖ +
        ‖(1/t^2) • massMSGenerator m2‖ := norm_add_le _ _
    _ ≤ (‖freeMSGenerator‖ + ‖(1/t) • inverseScaleMSGenerator r‖) +
        ‖(1/t^2) • massMSGenerator m2‖ := add_le_add_left (norm_add_le _ _) _
    _ = 1 + ‖inverseScaleMSGenerator r‖/t + |m2|/t^2 := by
      rw [ms_free_norm,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,hinv,hinv2,ms_mass_norm]
      ring
    _ ≤ 1 + (1+R)/t + B/t^2 := by
      apply add_le_add
      · apply add_le_add_right
        apply div_le_div_of_nonneg_right _ ht.le
        exact (ms_inverse_scale_norm r).trans (by linarith)
      · exact div_le_div_of_nonneg_right hm (sq_nonneg t)


/-- Source coefficient regularity kept in the MS layer, without importing
paper aggregation or any already constructed solution. -/
lemma ms_parameter_generator_continuous (r m2 : ℝ) :
    ContinuousOn (fun x => msGenerator x r m2) (Ioi 0) := by
  intro x hx
  have hn : x ≠ 0 := ne_of_gt hx
  have hn2 : x^2 ≠ 0 := pow_ne_zero 2 hn
  have hc : ContinuousAt (fun u => msGenerator u r m2) x := by
    apply continuousAt_pi.mpr; intro i
    apply continuousAt_pi.mpr; intro j
    rcases i with ⟨im,iq⟩; rcases j with ⟨jm,jq⟩
    fin_cases im <;> fin_cases iq <;> fin_cases jm <;> fin_cases jq <;>
      simp [msGenerator,fromBlocks,Mat2.ofEntries,hn] <;> fun_prop
  exact hc.continuousWithinAt

/-- The actual raw source is locally integrable, with no solver hypothesis. -/
theorem ms_raw_locally_integrable (r m2 xStar ell : ℝ) :
    LocallyIntegrableOn (msUVData r m2 xStar ell).rawGenerator (Ioi (0:ℝ)) volume := by
  have he : (msUVData r m2 xStar ell).rawGenerator=(fun t=>msGenerator t r m2) :=
    funext (msUVData_rawGenerator r m2 xStar ell)
  rw [he]
  exact (ms_parameter_generator_continuous r m2).locallyIntegrableOn measurableSet_Ioi

noncomputable def msRawEnvelope (R B t : ℝ) : ℝ := 1+(1+R)/t+B/t^2

lemma ms_raw_envelope_continuous (R B : ℝ) : ContinuousOn (msRawEnvelope R B) (Ioi 0) := by
  intro t ht
  have hn : t ≠ 0 := ne_of_gt ht
  have hn2 : t^2 ≠ 0 := pow_ne_zero 2 hn
  exact (by unfold msRawEnvelope; fun_prop : ContinuousAt (msRawEnvelope R B) t).continuousWithinAt

/-- Explicit finite mass from the actual coefficient. A coarse closed form is
sufficient for the common-cutoff theorem and does not assume a bound on W. -/
theorem ms_raw_uniform_mass {r m2 R B l b : ℝ}
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hr : |r| ≤ R) (hm : |m2| ≤ B) (hl : 0<l) (hlb : l ≤ b) :
    (∫ t in Icc l b, ‖msGenerator t r m2‖) ≤ (b-l)*(1+(1+R)/l+B/l^2) := by
  have hsub : Icc l b⊆Ioi (0:ℝ) := fun t ht=>hl.trans_le ht.1
  have hi : IntegrableOn (fun t => ‖msGenerator t r m2‖) (Icc l b) volume :=
    ((ms_parameter_generator_continuous r m2).mono hsub).norm.integrableOn_compact isCompact_Icc
  have hc : IntegrableOn (fun _ : ℝ=>msRawEnvelope R B l) (Icc l b) := integrableOn_const (hs := ne_of_lt (isCompact_Icc.measure_lt_top))
  have hb : ∀ t∈Icc l b, ‖msGenerator t r m2‖ ≤ msRawEnvelope R B l := by
    intro t ht
    have ht0 := hl.trans_le ht.1
    have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ 1+R) hl ht.1
    have h2 := div_le_div_of_nonneg_left hB (sq_pos_of_pos hl)
      (pow_le_pow_left₀ hl.le ht.1 2)
    have hh := ms_raw_uniform_norm hR hB hr hm ht0
    unfold msRawEnvelope
    linarith
  have hh := integral_mono_ae hi hc (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hb t ht)
  exact hh.trans_eq (by simp [integral_const,Real.volume_Icc,hlb,msRawEnvelope,smul_eq_mul,mul_comm])

end Mukanov

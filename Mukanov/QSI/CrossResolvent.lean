import Mukanov.QSI.StationaryDynamics

namespace Mukanov
open MeasureTheory
open scoped Matrix.Norms.L2Operator

/-- The source cross-noise resolvent uses A + lambda I, not A - lambda I. -/
def qsiShiftedDrift (mu lam : ℝ) : Mat2 := qsiDrift mu + lam • (1 : Mat2)

theorem qsiShiftedDrift_det (mu lam : ℝ) :
    Matrix.det (qsiShiftedDrift mu lam) = lam^2-3*lam+mu^2 := by
  simp [qsiShiftedDrift,qsiDrift,Mat2.ofEntries,Matrix.det_fin_two]
  ring

theorem qsiShiftedDrift_det_pos {mu lam : ℝ} (hm : 0 < mu) (hl : lam ≤ 0) :
    0 < Matrix.det (qsiShiftedDrift mu lam) := by
  rw [qsiShiftedDrift_det]
  nlinarith [sq_nonneg lam,sq_pos_of_pos hm]

theorem qsiShiftedDrift_isUnit {mu lam : ℝ} (hm : 0 < mu) (hl : lam ≤ 0) :
    IsUnit (qsiShiftedDrift mu lam) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (qsiShiftedDrift_det_pos hm hl).ne')

/-- Explicit inverse with the original ordering and signs. -/
theorem qsiShiftedDrift_inv {mu lam : ℝ} (hm : 0 < mu) (hl : lam ≤ 0) :
    (qsiShiftedDrift mu lam)⁻¹ = (lam^2-3*lam+mu^2)⁻¹ •
      Mat2.ofEntries (lam-3) (-1) (mu^2) lam := by
  rw [Matrix.inv_def,qsiShiftedDrift_det]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qsiShiftedDrift,qsiDrift,Mat2.ofEntries,Matrix.adjugate_fin_two] <;> ring_nf <;> simp

/-- Oriented matrix exponential integral on every real finite interval. -/
theorem matrixExp_integral_resolvent (B : Mat2) (hB : IsUnit B) (N : ℝ) :
    (∫ s in (0:ℝ)..N, NormedSpace.exp (s • B)) =
      B⁻¹ * (NormedSpace.exp (N • B)-1) := by
  have hi : B⁻¹*B=1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hB)
  have hd (s : ℝ) : HasDerivAt
      (fun t => B⁻¹*(NormedSpace.exp (t • B)-1)) (NormedSpace.exp (s • B)) s := by
    have h := (hasDerivAt_exp_smul_const B s).sub_const (1 : Mat2)
    have he : NormedSpace.exp (s • B)*B = B*NormedSpace.exp (s • B) := by
      exact ((Commute.refl B).smul_left s).exp_left.eq
    have h' := h.const_mul B⁻¹
    simpa only [he,← mul_assoc,hi,one_mul] using h'
  have hc : Continuous (fun s : ℝ => NormedSpace.exp (s • B)) :=
    continuous_iff_continuousAt.mpr (fun s => (hasDerivAt_exp_smul_const B s).continuousAt)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable 0 N)
  simpa using h

/-- The scalar drift shift commutes with A; diffusion D need not commute. -/
theorem qsiShiftedDrift_exp (mu lam s : ℝ) :
    NormedSpace.exp (s • qsiShiftedDrift mu lam) = Real.exp (lam*s) • qsiXMatrix mu s := by
  have hc : Commute ((s*lam) • (1 : Mat2)) (s • qsiDrift mu) := by
    exact (Commute.one_left _).smul_left (s*lam)
  unfold qsiShiftedDrift
  rw [smul_add,smul_smul,add_comm,Matrix.exp_add_of_commute _ _ hc]
  rw [matrix2_exp_scalar]
  simp only [qsiXMatrix,qsiDriftMatrix,smul_mul_assoc,one_mul]
  congr 1
  ring

/-- Cross-noise primitive, with the source diffusion and projection order. -/
def matrixCrossEntryCLM (D : Mat2) (c : Quad → ℝ) : Mat2 →L[ℝ] ℝ where
  toFun B := ∑ a, ∑ b, B 0 a*D a b*c b
  map_add' A B := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' r B := by simp [Finset.mul_sum,mul_assoc,mul_add]
  cont := by fun_prop

noncomputable def qsiCrossNoiseIntegral (mu lam : ℝ) (D : Mat2) (c : Quad → ℝ) (N : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..N, ∑ a, ∑ b,
    (Real.sqrt mu*qsiXMatrix mu s 0 a)*D a b*(Real.exp (lam*s)*c b)

/-- Exact identity for the same cross integral. No symmetry or commutation
of D is needed for this identity. -/
theorem qsiCrossNoiseIntegral_resolvent {mu lam : ℝ} (hm : 0 < mu) (hl : lam ≤ 0)
    (D : Mat2) (c : Quad → ℝ) (N : ℝ) :
    qsiCrossNoiseIntegral mu lam D c N = Real.sqrt mu*
      ∑ a, ∑ b, ((qsiShiftedDrift mu lam)⁻¹*
        (NormedSpace.exp (N • qsiShiftedDrift mu lam)-1)) 0 a*D a b*c b := by
  have hc : Continuous (fun s : ℝ => NormedSpace.exp (s • qsiShiftedDrift mu lam)) :=
    continuous_iff_continuousAt.mpr (fun s => (hasDerivAt_exp_smul_const (qsiShiftedDrift mu lam) s).continuousAt)
  have h := (matrixCrossEntryCLM D c).intervalIntegral_comp_comm (μ := volume)
    (hc.intervalIntegrable 0 N)
  rw [matrixExp_integral_resolvent _ (qsiShiftedDrift_isUnit hm hl)] at h
  unfold qsiCrossNoiseIntegral
  calc
    _ = Real.sqrt mu*(∫ s in (0:ℝ)..N,
        matrixCrossEntryCLM D c (NormedSpace.exp (s • qsiShiftedDrift mu lam))) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      dsimp only
      rw [qsiShiftedDrift_exp]
      simp [matrixCrossEntryCLM,Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm,mul_add]
      ring
    _ = _ := by rw [h]; rfl

end Mukanov

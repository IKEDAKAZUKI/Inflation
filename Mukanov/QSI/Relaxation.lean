import Mukanov.QSI.StationaryDynamics

namespace Mukanov
open Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable def qsiGap (mu : ℝ) : ℝ := Real.sqrt (9 - 4*mu^2)
noncomputable def qsiEigenvalue (mu : ℝ) (i : Quad) : ℝ :=
  if i = 0 then (-3 + qsiGap mu)/2 else (-3 - qsiGap mu)/2
noncomputable def qsiEigenbasis (mu : ℝ) : Mat2 :=
  Mat2.ofEntries 1 1 (qsiEigenvalue mu 0) (qsiEigenvalue mu 1)
noncomputable def qsiDiagonal (mu : ℝ) : Mat2 := Matrix.diagonal (qsiEigenvalue mu)

lemma qsiGap_properties {mu : ℝ} (hmu : 0 < mu) (hl : mu < 3/2) :
    0 < qsiGap mu ∧ qsiGap mu < 3 ∧ (qsiGap mu)^2 = 9 - 4*mu^2 := by
  have hpos : 0 < 9 - 4*mu^2 := by nlinarith
  have hs := Real.sq_sqrt hpos.le
  have hn := Real.sqrt_nonneg (9 - 4*mu^2)
  exact ⟨Real.sqrt_pos.mpr hpos, by unfold qsiGap; nlinarith, hs⟩

lemma qsiEigenvalue_neg {mu : ℝ} (hmu : 0 < mu) (hl : mu < 3/2) (i : Quad) :
    qsiEigenvalue mu i < 0 := by
  have hg := qsiGap_properties hmu hl
  fin_cases i <;> simp only [qsiEigenvalue] <;> norm_num <;> linarith

lemma qsiEigenbasis_det (mu : ℝ) : Matrix.det (qsiEigenbasis mu) = -qsiGap mu := by
  simp [qsiEigenbasis, qsiEigenvalue, Mat2.ofEntries, Matrix.det_fin_two]
  ring

lemma qsiEigenbasis_unit {mu : ℝ} (hmu : 0 < mu) (hl : mu < 3/2) :
    IsUnit (qsiEigenbasis mu) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  rw [qsiEigenbasis_det]
  exact neg_ne_zero.mpr (ne_of_gt (qsiGap_properties hmu hl).1)

lemma qsiEigenbasis_relation {mu : ℝ} (hmu : 0 < mu) (hl : mu < 3/2) :
    qsiDrift mu * qsiEigenbasis mu = qsiEigenbasis mu * qsiDiagonal mu := by
  have hs := (qsiGap_properties hmu hl).2.2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qsiDrift, qsiEigenbasis, qsiEigenvalue, qsiDiagonal,
      Mat2.ofEntries, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

/-- Similarity is proved for the existing dissipative drift; no Hamiltonian
propagation result is used. -/
theorem qsiXMatrix_diagonalization {mu : ℝ} (hmu : 0 < mu) (hl : mu < 3/2) (N : ℝ) :
    qsiXMatrix mu N = qsiEigenbasis mu * NormedSpace.exp (N • qsiDiagonal mu) *
      (qsiEigenbasis mu)⁻¹ := by
  have hu := qsiEigenbasis_unit hmu hl
  have hi : qsiEigenbasis mu * (qsiEigenbasis mu)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have he : qsiDrift mu = qsiEigenbasis mu * qsiDiagonal mu * (qsiEigenbasis mu)⁻¹ := by
    rw [← qsiEigenbasis_relation hmu hl, Matrix.mul_assoc, hi, mul_one]
  unfold qsiXMatrix qsiDriftMatrix
  rw [he]
  have hscale : N • (qsiEigenbasis mu * qsiDiagonal mu * (qsiEigenbasis mu)⁻¹) =
      qsiEigenbasis mu * (N • qsiDiagonal mu) * (qsiEigenbasis mu)⁻¹ := by
    simp only [Matrix.smul_mul, Matrix.mul_smul]
  rw [hscale]
  exact Matrix.exp_conj _ _ hu

lemma qsiDiagonal_exp (mu N : ℝ) :
    NormedSpace.exp (N • qsiDiagonal mu) =
      Matrix.diagonal (fun i => Real.exp (N * qsiEigenvalue mu i)) := by
  have he : N • qsiDiagonal mu = Matrix.diagonal (fun i => N*qsiEigenvalue mu i) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [qsiDiagonal]
  rw [he, Matrix.exp_diagonal, Pi.exp_def]
  simp only [← Real.exp_eq_exp_ℝ]

/-- Actual matrix-exponential decay throughout the open light-mass regime. -/
theorem qsiXMatrix_tendsto_zero {mu : ℝ} (hmu : 0 < mu) (hl : mu < 3/2) :
    Tendsto (qsiXMatrix mu) atTop (𝓝 (0 : Mat2)) := by
  have he (i : Quad) : Tendsto (fun N : ℝ => Real.exp (N*qsiEigenvalue mu i))
      atTop (𝓝 0) := by
    have ht : Tendsto (fun N : ℝ => qsiEigenvalue mu i * N) atTop atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (qsiEigenvalue_neg hmu hl i) tendsto_id
    simpa only [Function.comp_def, mul_comm] using Real.tendsto_exp_atBot.comp ht
  have hd : Tendsto (fun N : ℝ => NormedSpace.exp (N • qsiDiagonal mu))
      atTop (𝓝 (0 : Mat2)) := by
    simp only [qsiDiagonal_exp]
    apply tendsto_pi_nhds.mpr; intro i
    apply tendsto_pi_nhds.mpr; intro j
    by_cases hij : i = j
    · subst j; simpa using he i
    · simpa [Matrix.diagonal_apply, hij] using (tendsto_const_nhds :
        Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0))
  have hp : Tendsto (fun N : ℝ => qsiEigenbasis mu *
      NormedSpace.exp (N • qsiDiagonal mu) * (qsiEigenbasis mu)⁻¹)
      atTop (𝓝 (qsiEigenbasis mu * (0 : Mat2) * (qsiEigenbasis mu)⁻¹)) :=
    (tendsto_const_nhds.mul hd).mul tendsto_const_nhds
  simpa only [← qsiXMatrix_diagonalization hmu hl, mul_zero, zero_mul] using hp

/-- The algebraic Lyapunov solution is the limit of the actual integrated noise. -/
theorem qsiNoise_tendsto_stationary {mu : ℝ} (hmu : 0 < mu) (hl : mu < 3/2)
    (a b c : ℝ) :
    Tendsto (fun N => qsiNoise mu N (qsiDiffusionMatrix a b c)) atTop
      (𝓝 (qsiStationaryCovariance mu a b c)) := by
  have hx := qsiXMatrix_tendsto_zero hmu hl
  have ht : Tendsto (fun N => (qsiXMatrix mu N).transpose) atTop (𝓝 (0 : Mat2)) := by
    simpa only [Function.comp_def, id_eq, Mat2.transpose, Matrix.transpose_zero] using
      ((continuous_id.matrix_transpose.tendsto (0 : Mat2)).comp hx)
  have hp : Tendsto (fun N => qsiStationaryCovariance mu a b c -
      qsiXMatrix mu N * qsiStationaryCovariance mu a b c * (qsiXMatrix mu N).transpose)
      atTop (𝓝 (qsiStationaryCovariance mu a b c - (0 : Mat2)*
        qsiStationaryCovariance mu a b c*0)) :=
    tendsto_const_nhds.sub ((hx.mul tendsto_const_nhds).mul ht)
  simpa only [← qsiNoise_stationary_formula hmu.ne', zero_mul, sub_zero] using hp

end Mukanov

import Inflation.MukhanovSasaki.UVHypotheses

namespace Inflation
open Filter Topology Set MeasureTheory
open scoped Matrix.Norms.L2Operator

lemma hamiltonian4_smul (c : ℝ) {H : Mat4}
    (hH : H.transpose * omega4 + omega4 * H = 0) :
    (c • H).transpose * omega4 + omega4 * (c • H) = 0 := by
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    ← smul_add, hH, smul_zero]

lemma orthogonal_conjugate_hamiltonian {U H : Mat4}
    (ho : U.transpose * U = 1) (hs : IsPaperSymplectic U)
    (hH : H.transpose * omega4 + omega4 * H = 0) :
    (U.transpose * H * U).transpose * omega4 +
      omega4 * (U.transpose * H * U) = 0 := by
  have hc : U * omega4 = omega4 * U := by
    calc
      _ = U * omega4 * (U.transpose * U) := by rw [ho, mul_one]
      _ = (U * omega4 * U.transpose) * U := by noncomm_ring
      _ = _ := by rw [hs]
  have ht : omega4 * U.transpose = U.transpose * omega4 := by
    have hh := congrArg Matrix.transpose hc
    simpa only [Matrix.transpose_mul, omega4_transpose, Matrix.neg_mul,
      Matrix.mul_neg, neg_inj] using hh
  calc
    _ = U.transpose * H.transpose * (U * omega4) +
        (omega4 * U.transpose) * H * U := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
      noncomm_ring
    _ = U.transpose * H.transpose * (omega4 * U) +
        (U.transpose * omega4) * H * U := by rw [hc, ht]
    _ = U.transpose * (H.transpose * omega4 + omega4 * H) * U := by noncomm_ring
    _ = 0 := by rw [hH]; simp

lemma msOscillatoryKernel_hamiltonian (r t : ℝ) :
    (msOscillatoryKernel r t).transpose * omega4 +
      omega4 * msOscillatoryKernel r t = 0 := by
  ext i j
  rcases i with ⟨im, iq⟩; rcases j with ⟨jm, jq⟩
  fin_cases im <;> fin_cases iq <;> fin_cases jm <;> fin_cases jq <;>
    simp [msOscillatoryKernel, msModeTensor, msOscillatoryQuadrature,
      msQuadratureZ, msQuadratureQ, fromBlocks, Mat2.ofEntries, omega4,
      Mat2.omega, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

lemma massMSGenerator_hamiltonian (m2 : ℝ) :
    (massMSGenerator m2).transpose * omega4 + omega4 * massMSGenerator m2 = 0 := by
  ext i j
  rcases i with ⟨im, iq⟩; rcases j with ⟨jm, jq⟩
  fin_cases im <;> fin_cases iq <;> fin_cases jm <;> fin_cases jq <;>
    simp [massMSGenerator, fromBlocks, Mat2.ofEntries, omega4, Mat2.omega,
      Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

lemma rotateKernel_hamiltonian (t : ℝ) {H : Mat4}
    (hH : H.transpose * omega4 + omega4 * H = 0) :
    (rotateKernel t H).transpose * omega4 + omega4 * rotateKernel t H = 0 := by
  have hh := orthogonal_conjugate_hamiltonian (U := bsRotation4 t)
    (BS4.rotation4_orthogonal t) (bsRotation4_symplectic t) hH
  simpa only [bsRotation4_transpose, rotateKernel] using hh

lemma msUV_kernel_hamiltonian (r m2 xStar ell x : ℝ) :
    let d := msUVData r m2 xStar ell
    (d.KoscRot x + d.KremRot x).transpose * omega4 +
      omega4 * (d.KoscRot x + d.KremRot x) = 0 := by
  have ho := rotateKernel_hamiltonian ((msUVData r m2 xStar ell).theta x)
    (hamiltonian4_smul (1/x) (msOscillatoryKernel_hamiltonian r (x-xStar)))
  have hr := rotateKernel_hamiltonian ((msUVData r m2 xStar ell).theta x)
    (hamiltonian4_smul (1/x^2) (orthogonal_conjugate_hamiltonian
      (freeRotation4_orthogonal (x-xStar)) (freeRotation4_symplectic (x-xStar))
      (massMSGenerator_hamiltonian m2)))
  change ((msUVData r m2 xStar ell).KoscRot x).transpose * omega4 +
    omega4 * (msUVData r m2 xStar ell).KoscRot x = 0 at ho
  change ((msUVData r m2 xStar ell).KremRot x).transpose * omega4 +
    omega4 * (msUVData r m2 xStar ell).KremRot x = 0 at hr
  dsimp only
  simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
  have hh := congrArg₂ (fun A B : Mat4 => A + B) ho hr
  simp only [zero_add] at hh
  convert hh using 1 <;> abel

lemma msUV_theta_continuous (r m2 xStar ell : ℝ) (he : 0 < ell) :
    ContinuousOn (fun u => (msUVData r m2 xStar ell).r u/u) (Ioi ell) := by
  apply continuousOn_const.div continuousOn_id
  intro x hx
  exact ne_of_gt (he.trans hx)

lemma msUV_remainder_continuous {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) :
    ContinuousOn (msUVData r m2 xStar ell).KremRot (Ioi ell) := by
  let d := msUVData r m2 xStar ell
  have h := msUV_hypotheses (m2 := m2) hr he hs
  intro x hx
  have ht := (dressingAngle_derivative_on_domain h
    (msUV_theta_continuous r m2 xStar ell he) hx).continuousAt
  have hrem := (msRemainder_continuous m2 xStar).continuousAt
    (isOpen_Ioi.mem_nhds (he.trans hx))
  have hc : ContinuousAt d.KremRot x := by
    unfold UVKernelData.KremRot rotateKernel
    simp only [bsRotation4_scalar_form]
    change ContinuousAt (fun u =>
      (Real.cos (-d.theta u) • (1:Mat4) + Real.sin (-d.theta u) • BS4.kBS4) *
        msInteractionRemainder m2 xStar u *
      (Real.cos (d.theta u) • (1:Mat4) + Real.sin (d.theta u) • BS4.kBS4)) x
    fun_prop
  exact hc.continuousWithinAt

noncomputable def msTailCutoff (r ell : ℝ) : ℝ :=
  max (ell + 1) (2 * msPrimitiveConstant r)

lemma msTailCutoff_gt (r ell : ℝ) : ell < msTailCutoff r ell := by
  have := le_max_left (ell+1) (2*msPrimitiveConstant r)
  dsimp [msTailCutoff]
  linarith

lemma msUV_primitive_small {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) :
    ∀ x ∈ Ici (msTailCutoff r ell),
      ‖(msUVData r m2 xStar ell).P x‖ ≤ (1/2 : ℝ) := by
  intro x hx
  have hxell : ell < x := (msTailCutoff_gt r ell).trans_le hx
  have hp : 0 < x := he.trans hxell
  apply ((msUV_hypotheses hr he hs).oscillatoryPrimitiveBound x hxell.le).trans
  change msPrimitiveConstant r / x ≤ (1/2 : ℝ)
  apply (div_le_iff₀ hp).mpr
  have hh := (le_max_right (ell+1) (2*msPrimitiveConstant r)).trans hx
  linarith

lemma matrix_inv_continuousAt_of_isUnit {A : Mat4} (ha : IsUnit A) :
    ContinuousAt (fun B : Mat4 => B⁻¹) A := by
  obtain ⟨u, hu⟩ := ha
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  rw [← hu]
  exact NormedRing.inverse_continuousAt u

lemma msUV_transformed_continuous {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) :
    let d := msUVData r m2 xStar ell
    ContinuousOn (fun x => nearIdentityGenerator (d.P x) (d.KoscRot x) (d.KremRot x))
      (Ici (msTailCutoff r ell)) := by
  let d := msUVData r m2 xStar ell
  have h := msUV_hypotheses (m2 := m2) hr he hs
  have hco := (msUV_oscillation_continuous r m2 ell (he.trans_le hs)).mono
    (Ioi_subset_Ioi he.le)
  dsimp only
  intro x hx
  have hxe : ell < x := (msTailCutoff_gt r ell).trans_le hx
  have hp := (oscillatoryPrimitive_derivative_on_domain h hco hxe).continuousAt
  have ho := hco.continuousAt (isOpen_Ioi.mem_nhds hxe)
  have hk := (msUV_remainder_continuous (m2 := m2) hr he hs).continuousAt (isOpen_Ioi.mem_nhds hxe)
  have hsub : ContinuousAt (fun t : ℝ => (1 : Mat4)-d.P t) x :=
    continuousAt_const.sub hp
  have hi : ContinuousAt (fun t : ℝ => ((1 : Mat4)-d.P t)⁻¹) x :=
    (matrix_inv_continuousAt_of_isUnit (A := (1 : Mat4)-d.P x)
      (nearIdentity_isUnit (msUV_primitive_small (m2 := m2) hr he hs x hx))).comp_of_eq hsub rfl
  have hc : ContinuousAt
      (fun t => nearIdentityGenerator (d.P t) (d.KoscRot t) (d.KremRot t)) x := by
    dsimp [d] at hp ho hk hi hsub ⊢
    unfold nearIdentityGenerator
    fun_prop
  exact hc.continuousWithinAt

end Inflation

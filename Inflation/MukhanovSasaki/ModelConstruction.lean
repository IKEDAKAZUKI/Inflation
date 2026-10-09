import Inflation.MukhanovSasaki.KernelRegularity
import Inflation.Ultraviolet.ModeCovariance
import Inflation.MukhanovSasaki.UVRate
import Inflation.Ultraviolet.ConstantTurnSeparation

namespace Inflation
open Filter Topology Set MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder

lemma msUV_remainder_measurable {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) :
    AEStronglyMeasurable (msUVData r m2 xStar ell).KremRot
      (volume.restrict (Ici (msTailCutoff r ell))) :=
  ((msUV_remainder_continuous hr he hs).mono
    (fun _ hx => (msTailCutoff_gt r ell).trans_le hx)).aestronglyMeasurable measurableSet_Ici

noncomputable def msCanonicalF {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) : ℝ → Mat4 :=
  let d := msUVData r m2 xStar ell
  dressedFundamental (msTailCutoff r ell) d.P d.KoscRot d.KremRot
    (uv_transformed_generator_integrable (msUV_hypotheses hr he hs)
      (msTailCutoff_gt r ell).le (msUV_primitive_small hr he hs)
      (msUV_remainder_measurable hr he hs)
      ((msUV_transformed_continuous hr he hs).aestronglyMeasurable measurableSet_Ici))

noncomputable def msCanonicalW {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) : ℝ → Mat4 :=
  restoredFundamental (msUVData r m2 xStar ell).rawFrame (msCanonicalF (m2 := m2) hr he hs)

/-- Kernel hypotheses and regularity follow from MS parameters. -/
theorem msCanonicalF_spec {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) :
    let d := msUVData r m2 xStar ell
    let F := msCanonicalF (m2 := m2) hr he hs
    Tendsto F atTop (𝓝 (1 : Mat4)) ∧
    (∀ x > msTailCutoff r ell, HasDerivAt F ((d.KoscRot x+d.KremRot x)*F x) x) ∧
    (∀ x > msTailCutoff r ell, IsPaperSymplectic (F x)) ∧
    (∃ b ≥ msTailCutoff r ell, ∀ x ≥ b,
      ‖F x-1‖ ≤ uvLinearConstant (msMultiplierConstant r m2 ell) *
        (d.epsOsc x+d.epsRem x) ∧
      ‖(F x)⁻¹-1‖ ≤ uvLinearConstant (msMultiplierConstant r m2 ell) *
        (d.epsOsc x+d.epsRem x)) := by
  exact uv_canonical_quantitative_construction (msUV_hypotheses hr he hs)
    (msTailCutoff_gt r ell).le (msUV_primitive_small hr he hs)
    (msUV_remainder_measurable hr he hs)
    ((msUV_transformed_continuous hr he hs).aestronglyMeasurable measurableSet_Ici)
    ((msUV_oscillation_continuous r m2 ell (he.trans_le hs)).mono (Ioi_subset_Ioi he.le))
    ((msUV_transformed_continuous hr he hs).mono Ioi_subset_Ici_self)
    (fun x _ => msUV_kernel_hamiltonian r m2 xStar ell x)

/-- Raw MS dynamics of the same constructed fundamental matrix. -/
theorem msCanonicalW_ode {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) {x : ℝ}
    (hx : msTailCutoff r ell < x) :
    HasDerivAt (msCanonicalW (m2 := m2) hr he hs)
      (msGenerator x r m2 * msCanonicalW (m2 := m2) hr he hs x) x := by
  have hd := (msCanonicalF_spec (m2 := m2) hr he hs).2.1 x hx
  have hh := uv_restoredFundamental_hasDerivAt (msUV_hypotheses hr he hs)
    (msUV_theta_continuous r m2 xStar ell he) ((msTailCutoff_gt r ell).trans hx) hd
  simpa only [msUVData_rawGenerator, msCanonicalW] using hh

theorem msCanonicalW_symplectic {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) {x : ℝ}
    (hx : msTailCutoff r ell < x) :
    IsPaperSymplectic (msCanonicalW (m2 := m2) hr he hs x) :=
  paperSymplectic_mul (uv_rawFrame_symplectic (msUVData r m2 xStar ell) x)
    ((msCanonicalF_spec (m2 := m2) hr he hs).2.2.1 x hx)

/-- Independently specified positive-frequency modes for the actual dressed kernel. -/
theorem msCanonical_positiveFrequency {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) :
    let d := msUVData r m2 xStar ell
    let F := msCanonicalF (m2 := m2) hr he hs
    PositiveFrequencyBoundary (fun x => d.KoscRot x+d.KremRot x)
      (msTailCutoff r ell) (fun x => complexify4 (F x)*positiveFrequencyFrame) :=
  positiveFrequency_boundary_exists (msCanonicalF_spec hr he hs).2.1
    (msCanonicalF_spec hr he hs).1

/-- Any independent dressed boundary solution has the same raw covariance. -/
theorem ms_boundary_raw_covariance {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) {M : ℝ → PositiveModes}
    (hM : PositiveFrequencyBoundary
      (fun x => (msUVData r m2 xStar ell).KoscRot x +
        (msUVData r m2 xStar ell).KremRot x) (msTailCutoff r ell) M)
    {x : ℝ} (hx : msTailCutoff r ell < x) :
    modeCovariance (complexify4 ((msUVData r m2 xStar ell).rawFrame x) * M x) =
      symplecticVacuumCovariance (msCanonicalW (m2 := m2) hr he hs x) := by
  have hf := msCanonicalF_spec (m2 := m2) hr he hs
  have hm := positiveFrequency_boundary_unique hf.2.1
    (fun u _ => msUV_kernel_hamiltonian r m2 xStar ell u) hf.1 hM x hx
  rw [hm, ← Matrix.mul_assoc, ← complexify4_mul]
  exact positiveFrequency_covariance _

/-- Exact preparation-surface transport uses the same raw fundamental matrix. -/
theorem ms_exact_surface_transport {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) {x y : ℝ}
    (hy : msTailCutoff r ell < y) :
    let W := msCanonicalW (m2 := m2) hr he hs
    fundamentalFlow W x y * symplecticVacuumCovariance (W y) *
      (fundamentalFlow W x y).transpose = symplecticVacuumCovariance (W x) :=
  fundamentalFlow_covariance_consistency _ x y (msCanonicalW_symplectic hr he hs hy)

/-- Concrete nonzero-turn MS model: a finite final scale is constructed, with
common state limits and distinct response behavior on explicit preparation sequences. -/
theorem ms_state_channel_separation {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) :
    let d := msUVData r m2 xStar ell
    let F := msCanonicalF (m2 := m2) hr he hs
    let W := msCanonicalW (m2 := m2) hr he hs
    ∃ x > msTailCutoff r ell, 0 < x ∧ ‖F x-1‖ < (1/2 : ℝ) ∧
      (∀ phi : ℝ, Tendsto
        (fun j => fundamentalFlow W x (preparationSubsequence x r phi j) *
          ((1/2 : ℝ) • (1 : Mat4)) *
          (fundamentalFlow W x (preparationSubsequence x r phi j)).transpose)
        atTop (𝓝 (symplecticVacuumCovariance (W x)))) ∧
      (∀ phi : ℝ, Tendsto
        (fun j => flowResponse W x (preparationSubsequence x r phi j)) atTop
        (𝓝 (Matrix.det (systemBlock (W x * bsRotation4 (-d.theta x-phi)))))) ∧
      ¬ ∃ L, Tendsto (flowResponse W x) atTop (𝓝 L) := by
  exact uv_constant_turn_separation (msUV_hypotheses hr he hs)
    (msTailCutoff_gt r ell).le (msUV_primitive_small hr he hs)
    (msUV_remainder_measurable hr he hs)
    ((msUV_transformed_continuous hr he hs).aestronglyMeasurable measurableSet_Ici)
    ((msUV_oscillation_continuous r m2 ell (he.trans_le hs)).mono (Ioi_subset_Ioi he.le))
    ((msUV_transformed_continuous hr he hs).mono Ioi_subset_Ici_self)
    (fun x _ => msUV_kernel_hamiltonian r m2 xStar ell x)
    (msUV_theta_continuous r m2 xStar ell he) (fun _ => rfl)

end Inflation

import Mukanov.MS.ModelConstruction

namespace Mukanov
open Filter Topology Set Asymptotics
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- The raw positive-frequency candidate solves the concrete MS mode equation. -/
theorem ms_positive_modes_raw_ode {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) {x : ℝ}
    (hx : msTailCutoff r ell < x) :
    let W := msCanonicalW (m2 := m2) hr he hs
    ∀ i j, HasDerivAt (fun t => (complexify4 (W t)*positiveFrequencyFrame) i j)
      ((complexify4 (msGenerator x r m2) *
        (complexify4 (W x)*positiveFrequencyFrame)) i j) x := by
  have hh := modesOfRealCLM.hasFDerivAt.comp_hasDerivAt x
    (msCanonicalW_ode (m2 := m2) hr he hs hx)
  have hc : HasDerivAt
      (fun t => complexify4 (msCanonicalW (m2 := m2) hr he hs t)*positiveFrequencyFrame)
      (complexify4 (msGenerator x r m2) *
        (complexify4 (msCanonicalW (m2 := m2) hr he hs x)*positiveFrequencyFrame)) x := by
    simpa only [Function.comp_def, modesOfRealCLM_apply, complexify4_mul,
      Matrix.mul_assoc] using hh
  exact fun i j => hasDerivAt_pi.mp (hasDerivAt_pi.mp hc i) j

lemma ms_response_phase_identity {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) (x phi : ℝ) :
    Matrix.det (systemBlock (msCanonicalW (m2 := m2) hr he hs x *
      bsRotation4 (-(msUVData r m2 xStar ell).theta x-phi))) =
    Matrix.det (systemBlock (phaseOrbit ((msUVData r m2 xStar ell).theta x)
      (msCanonicalF (m2 := m2) hr he hs x) phi)) := by
  unfold msCanonicalW restoredFundamental UVKernelData.rawFrame UVKernelData.freeFrame
  rw [mul_assoc, mul_assoc, systemDet_mul_freeRotation_left]
  simp only [phaseOrbit, Matrix.mul_assoc]

/-- Two explicit preparation sequences for every nonzero-turn finite-mass MS
model. Their common covariance is identified against any independent boundary mode. -/
theorem ms_two_subsequences_independent_bd {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) :
    let d := msUVData r m2 xStar ell
    let W := msCanonicalW (m2 := m2) hr he hs
    ∃ x > msTailCutoff r ell, ∃ L0 L1 : ℝ, L0 ≠ L1 ∧
      Tendsto (fun j => flowResponse W x (preparationSubsequence x r 0 j)) atTop (𝓝 L0) ∧
      Tendsto (fun j => flowResponse W x (preparationSubsequence x r (Real.pi/2) j))
        atTop (𝓝 L1) ∧
      (∀ M : ℝ → PositiveModes,
        PositiveFrequencyBoundary (fun t => d.KoscRot t+d.KremRot t) (msTailCutoff r ell) M →
        ∀ phi : ℝ, Tendsto
          (fun j => fundamentalFlow W x (preparationSubsequence x r phi j) *
            ((1/2 : ℝ) • (1 : Mat4)) *
            (fundamentalFlow W x (preparationSubsequence x r phi j)).transpose)
          atTop (𝓝 (modeCovariance (complexify4 (d.rawFrame x)*M x)))) := by
  obtain ⟨x, hxa, _hx, hsmall, hstate, hresponse, _hn⟩ :=
    ms_state_channel_separation (m2 := m2) hr he hs
  refine ⟨x, hxa, _, _, ?_, hresponse 0, hresponse (Real.pi/2), ?_⟩
  · rw [ms_response_phase_identity, ms_response_phase_identity]
    exact phaseOrbit_distinct _ ((msCanonicalF_spec (m2 := m2) hr he hs).2.2.1 x hxa) hsmall
  · intro M hM phi
    rw [ms_boundary_raw_covariance hr he hs hM hxa]
    exact hstate phi

end Mukanov

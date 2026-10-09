import Mukanov.Paper.ConcreteCompletion
import Mukanov.Symplectic.GlobalFundamental

namespace Mukanov
open Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- The retained entropy block inherits the uncertainty condition as a
principal submatrix. No pure-environment substitution is made. -/
theorem quantum_covariance_entropy_marginal {V : Mat4}
    (hV : (covariance4Uncertainty V).PosSemidef) :
    IsQuantumCovariance (block22 V) := by
  have h := hV.submatrix (fun i : Fin 2 => ((1 : Fin 2), i))
  have he : covarianceUncertaintyMatrix (block22 V) =
      (covariance4Uncertainty V).submatrix
        (fun i : Fin 2 => ((1 : Fin 2), i)) (fun i : Fin 2 => ((1 : Fin 2), i)) := by
    ext i j
    simp [covarianceUncertaintyMatrix, covariance4Uncertainty, complexify2,
      complexify4, block22, omega4, Matrix.submatrix_apply]
  unfold IsQuantumCovariance
  rw [he]
  exact h

/-- One actual MS fundamental matrix on the entire positive half-line. -/
theorem ms_global_fundamental_exists {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) :
    ∃ W : ℝ → Mat4,
      (∀ x > 0, HasDerivAt W (msGenerator x r m2 * W x) x) ∧
      (∀ x > 0, IsPaperSymplectic (W x)) ∧
      (∀ x > msTailCutoff r ell, W x = msCanonicalW (m2 := m2) hr he hs x) :=
  hamiltonian_global_fundamental (he.trans (msTailCutoff_gt r ell))
    (msGenerator_continuous r m2) (fun x _ => msGenerator_hamiltonian x r m2)
    (fun x hx => msCanonicalW_ode hr he hs hx)
    (fun x hx => msCanonicalW_symplectic hr he hs hx)

/-- Exact covariance transport between arbitrary preparation surfaces. -/
theorem fundamentalFlow_vacuum_covariance_transport {W : ℝ → Mat4} {x t : ℝ}
    (ht : IsPaperSymplectic (W t)) :
    fundamentalFlow W x t * symplecticVacuumCovariance (W t) *
      (fundamentalFlow W x t).transpose = symplecticVacuumCovariance (W x) := by
  have he : fundamentalFlow W x t * W t = W x := by
    simp only [fundamentalFlow, mul_assoc, paperSymplectic_inv_mul ht, mul_one]
  calc
    _ = symplecticVacuumCovariance (fundamentalFlow W x t * W t) := by
      simp only [symplecticVacuumCovariance, Matrix.transpose_mul,
        Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
    _ = _ := by rw [he]

/-- Global raw BD existence, exact covariance transport and same-flow CP. -/
theorem ms_global_boundary_exists {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) :
    ∃ W : ℝ → Mat4, ∃ N : ℝ → PositiveModes,
      (∀ x > 0, HasDerivAt W (msGenerator x r m2 * W x) x) ∧
      (∀ x > 0, IsPaperSymplectic (W x)) ∧
      (∀ x > msTailCutoff r ell, W x = msCanonicalW (m2 := m2) hr he hs x) ∧
      RawPositiveFrequencyBoundary r m2 xStar ell 0 N ∧
      (∀ x, modeCovariance (N x) = symplecticVacuumCovariance (W x)) ∧
      (∀ x > 0, (covariance4Uncertainty (modeCovariance (N x))).PosSemidef) ∧
      (∀ x > 0, ∀ t > 0,
        fundamentalFlow W x t * modeCovariance (N t) *
          (fundamentalFlow W x t).transpose = modeCovariance (N x)) ∧
      (∀ VE : Mat2, IsQuantumCovariance VE → ∀ x > 0, ∀ t > 0,
        (msGaussianCPMatrix (systemBlock (fundamentalFlow W x t))
          (environmentBlock (fundamentalFlow W x t)) VE).PosSemidef) := by
  obtain ⟨W, hd, hsy, ht⟩ := ms_global_fundamental_exists (m2 := m2) hr he hs
  have hM := msCanonical_positiveFrequency (m2 := m2) hr he hs
  obtain ⟨N, hn, hnt, hcov⟩ := ms_raw_mode_extension_exists hr he hs hd ht hM
  refine ⟨W, N, hd, hsy, ht, ⟨hn, ms_raw_mode_dressed_limit hM.2 hnt⟩, hcov, ?_, ?_, ?_⟩
  · intro x hx
    rw [hcov x]
    exact symplecticVacuum_uncertainty (hsy x hx)
  · intro x _hx t ht0
    rw [hcov t, hcov x]
    exact fundamentalFlow_vacuum_covariance_transport (hsy t ht0)
  · intro VE hVE x hx t ht0
    exact ms_gaussian_cp_of_paperSymplectic
      (paperSymplectic_mul (hsy x hx) (paperSymplectic_inverse (hsy t ht0))) hVE

/-- Independent raw boundary modes agree everywhere on the positive domain. -/
theorem ms_global_raw_boundary_unique {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar)
    {N M : ℝ → PositiveModes}
    (hN : RawPositiveFrequencyBoundary r m2 xStar ell 0 N)
    (hM : RawPositiveFrequencyBoundary r m2 xStar ell 0 M) :
    ∀ x > 0, N x = M x := by
  obtain ⟨W, hd, hsy, ht⟩ := ms_global_fundamental_exists (m2 := m2) hr he hs
  intro x hx
  have hx' : max (0 : ℝ) 0 < x := by simpa only [max_self] using hx
  exact (ms_raw_boundary_unique hr he hs hd hsy ht hN x hx').1.trans
    (ms_raw_boundary_unique hr he hs hd hsy ht hM x hx').1.symm

/-- Quantitative convergence on one global flow, with no final-scale-dependent
choice of fundamental matrix and with independently specified raw BD data. -/
theorem ms_global_state_bound {r m2 xStar ell : ℝ}
    (hr : r ≠ 0) (he : 0 < ell) (hs : ell ≤ xStar) {W : ℝ → Mat4}
    (hd : ∀ x > 0, HasDerivAt W (msGenerator x r m2 * W x) x)
    (hsy : ∀ x > 0, IsPaperSymplectic (W x))
    (ht : ∀ x > msTailCutoff r ell, W x = msCanonicalW (m2 := m2) hr he hs x)
    {N : ℝ → PositiveModes} (hN : RawPositiveFrequencyBoundary r m2 xStar ell 0 N)
    (Sigma : ℝ → Mat4) (eps : ℝ → ℝ)
    (hIn : ∀ t ≥ ell, ‖Sigma t - (1/2 : ℝ) • (1 : Mat4)‖ ≤ eps t)
    (hEps : Tendsto eps atTop (𝓝 0)) (x : ℝ) (hx : 0 < x) :
    ∃ C b : ℝ, 0 ≤ C ∧ 0 < b ∧
      (∀ t ≥ b, ‖fundamentalFlow W x t * Sigma t * (fundamentalFlow W x t).transpose -
        modeCovariance (N x)‖ ≤ C * ((msUVData r m2 xStar ell).epsUV t + eps t)) ∧
      Tendsto (fun t => fundamentalFlow W x t * Sigma t * (fundamentalFlow W x t).transpose)
        atTop (𝓝 (modeCovariance (N x))) := by
  let d := msUVData r m2 xStar ell
  let J : ℝ → Mat4 := fun u => (d.rawFrame u)⁻¹ * W u
  let C0 := uvLinearConstant (msMultiplierConstant r m2 ell)
  have hf := msCanonicalF_spec (m2 := m2) hr he hs
  have heW : restoredFundamental d.rawFrame J = W := by
    funext u
    change d.rawFrame u * ((d.rawFrame u)⁻¹ * W u) = W u
    rw [← mul_assoc, paperSymplectic_mul_inv (uv_rawFrame_symplectic d u), one_mul]
  have heJ : ∀ u > msTailCutoff r ell, J u = msCanonicalF (m2 := m2) hr he hs u := by
    intro u hu
    change (d.rawFrame u)⁻¹ * W u = _
    rw [ht u hu]
    change (d.rawFrame u)⁻¹ * (d.rawFrame u * msCanonicalF (m2 := m2) hr he hs u) = _
    rw [← mul_assoc, paperSymplectic_inv_mul (uv_rawFrame_symplectic d u), one_mul]
  have htJ : Tendsto J atTop (𝓝 (1 : Mat4)) := by
    apply hf.1.congr'
    filter_upwards [eventually_gt_atTop (msTailCutoff r ell)] with u hu
    exact (heJ u hu).symm
  have hsJ : ∀ u > 0, IsPaperSymplectic (J u) := by
    intro u hu
    exact paperSymplectic_mul (paperSymplectic_inverse (uv_rawFrame_symplectic d u)) (hsy u hu)
  have hbJ : ∃ b ≥ (0 : ℝ), ∀ u ≥ b, ‖J u - 1‖ ≤ C0 * (d.epsOsc u + d.epsRem u) := by
    obtain ⟨b0, hba, hbb⟩ := hf.2.2.2
    refine ⟨max b0 (msTailCutoff r ell + 1), ?_, ?_⟩
    · exact (he.trans (msTailCutoff_gt r ell)).le.trans (hba.trans (le_max_left _ _))
    · intro u hu
      have hua : msTailCutoff r ell < u := by linarith [le_max_right b0 (msTailCutoff r ell + 1)]
      rw [heJ u hua]
      exact (hbb u ((le_max_left _ _).trans hu)).1
  have hC : 0 ≤ C0 := by
    dsimp [C0, uvLinearConstant]
    have := msMultiplierConstant_nonneg r m2 he
    positivity
  have hcov := (ms_raw_boundary_unique hr he hs hd hsy ht hN x
    (show max (0 : ℝ) 0 < x by simpa only [max_self] using hx)).2
  obtain ⟨C, b, hc, hb, hbound, hlim⟩ := raw_state_bound_of_normalized_tail d
    (msUV_hypotheses hr he hs) hC htJ hsJ hbJ Sigma eps hIn hEps x
  simp only [restoredFlow_eq_fundamentalFlow, heW, ← hcov] at hbound hlim
  exact ⟨C, b, hc, hb, hbound, hlim⟩

end Mukanov

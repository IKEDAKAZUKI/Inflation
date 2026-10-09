import Inflation.MukhanovSasaki.ChannelDictionary

namespace Inflation

/-- Exact one-environment noise amplifies a response-determinant error by a
bounded factor. The environment is kept fixed, not replaced by pure vacuum. -/
theorem one_environment_noise_polynomial_lipschitz {e a b M : ℝ}
    (he : 0≤e) (ha : |a|≤M) (hb : |b|≤M) :
    |(1-b)^2*e-(1-a)^2*e| ≤ 2*e*(1+M)* |b-a| := by
  have hab : |2-a-b|≤2*(1+M) := by
    have h1 := abs_add_le (1-a) (1-b)
    have h2 := abs_sub 1 a
    have h3 := abs_sub 1 b
    norm_num at h2 h3
    have hid : (1-a)+(1-b)=2-a-b := by ring
    rw [hid] at h1
    linarith
  have hid : (1-b)^2*e-(1-a)^2*e = e*(a-b)*(2-a-b) := by ring
  rw [hid,abs_mul,abs_mul,abs_of_nonneg he,abs_sub_comm a b]
  calc
    _ ≤ e* |b-a| * (2*(1+M)) :=
      mul_le_mul_of_nonneg_left hab (mul_nonneg he (abs_nonneg _))
    _ = _ := by ring

theorem one_environment_noise_amplitude_lipschitz {nu a b : ℝ}
    (hnu : 0≤nu) : abs (nu * abs (1-b) - nu * abs (1-a)) ≤ nu* |b-a| := by
  rw [← mul_sub,abs_mul,abs_of_nonneg hnu]
  apply mul_le_mul_of_nonneg_left _ hnu
  have h := abs_abs_sub_abs_le_abs_sub (1-b) (1-a)
  have he : (1-b)-(1-a)=a-b := by ring
  simpa only [he,abs_sub_comm a b] using h

/-- Actual noise matrices from two symplectic dilations and the same
positive-semidefinite environment. No lower bound on det Y is required. -/
theorem paper_dilation_noise_difference_bounds {S T : Mat4} {VE : Mat2} {M : ℝ}
    (hS : IsPaperSymplectic S) (hT : IsPaperSymplectic T) (hE : VE.PosSemidef)
    (hA : |Matrix.det (systemBlock S)|≤M) (hB : |Matrix.det (systemBlock T)|≤M) :
    |Matrix.det (msChannelNoise (environmentBlock T) VE)-
      Matrix.det (msChannelNoise (environmentBlock S) VE)| ≤
      2*Matrix.det VE*(1+M)* |Matrix.det (systemBlock T)-Matrix.det (systemBlock S)| ∧
    |Real.sqrt (Matrix.det (msChannelNoise (environmentBlock T) VE))-
      Real.sqrt (Matrix.det (msChannelNoise (environmentBlock S) VE))| ≤
      environmentSymplecticEigenvalue VE* |Matrix.det (systemBlock T)-Matrix.det (systemBlock S)| := by
  constructor
  · rw [msChannelNoise_det_from_symplectic (paperSymplectic_topLeft hS),
      msChannelNoise_det_from_symplectic (paperSymplectic_topLeft hT)]
    exact one_environment_noise_polynomial_lipschitz hE.det_nonneg hA hB
  · rw [msChannelNoise_y_identity (paperSymplectic_topLeft hS),
      msChannelNoise_y_identity (paperSymplectic_topLeft hT)]
    exact one_environment_noise_amplitude_lipschitz (Real.sqrt_nonneg _)

end Inflation

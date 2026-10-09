import Mukanov.Gaussian.CompletePositivity

namespace Mukanov

/-- Regression datum from the formalization audit: the legacy scalar-only
criterion accepts `X=0, Y=-I`, while the actual complex CP matrix rejects it. -/
noncomputable def negativeNoiseExample : GaussianChannel1 where
  X := 0
  Y := -(1 : Mat2)
  y_symm := by simp [Matrix.IsSymm]

/-- The scalar determinant inequality alone is too weak: it accepts the
negative-noise example. -/
theorem negativeNoise_scalarCriterion_holds :
    negativeNoiseExample.toOneModeGaussianData.CPScalar := by
  unfold negativeNoiseExample OneModeGaussianData.CPScalar OneModeGaussianData.y
    OneModeGaussianData.tau Mat2.det
  simp [Matrix.det_fin_two]
  norm_num

/-- The paper-facing physicality predicate correctly rejects the same datum. -/
theorem negativeNoise_not_physical : ¬ negativeNoiseExample.Physical := by
  intro h
  have hY := GaussianChannel1.physical_implies_noisePSD negativeNoiseExample h
  have h00 := hY.diag_nonneg (i := (0 : Fin 2))
  norm_num [negativeNoiseExample, Matrix.one_apply] at h00

end Mukanov

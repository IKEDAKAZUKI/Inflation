import Inflation.Features.QuadraticKick
import Inflation.Ultraviolet.Propagator

/-! The feature acts on the same correlated BD trajectory used by the ultraviolet theorem. -/
noncomputable section
set_option autoImplicit false
namespace Inflation.Features

/-- The kick-induced change of the exact transported Bunch-Davies covariance. -/
theorem bd_covariance_change {W : ℝ → Mat4}
    (hW : ∀ x>0,IsPaperSymplectic (W x)) (x : ℝ) {t : ℝ} (ht : 0<t) (g : ℝ) :
    let S := fundamentalFlow W x t
    let V := symplecticVacuumCovariance (W t)
    (S*kick g)*V*(S*kick g).transpose-symplecticVacuumCovariance (W x)=
      covarianceChange S V g :=
  transported_state_change _ _ _ (general_raw_vacuum_transport hW x ht) g

/-- The curvature-variance response for the full correlated Bunch-Davies input. -/
theorem bd_variance_change {W : ℝ → Mat4}
    (hW : ∀ x>0,IsPaperSymplectic (W x)) (x : ℝ) {t : ℝ} (ht : 0<t) (g : ℝ) :
    let S := fundamentalFlow W x t
    let V := symplecticVacuumCovariance (W t)
    ((S*kick g)*V*(S*kick g).transpose-symplecticVacuumCovariance (W x)) q q=
      -2*g*responseA S*responseB S V+g^2*(responseA S)^2*featureVariance V := by
  dsimp only
  rw [bd_covariance_change hW x ht g]
  apply equation62
  simp [symplecticVacuumCovariance,Matrix.transpose_mul]

end Inflation.Features

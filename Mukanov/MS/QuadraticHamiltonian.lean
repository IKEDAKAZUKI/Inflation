import Mathlib

namespace Mukanov
noncomputable def coupledMSLagrangian
    (Hconf aRho k aMs2 vz vzDot vs vsDot : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((vzDot - Hconf * vz + aRho * vs) ^ 2 +
     (vsDot - Hconf * vs) ^ 2 - k ^ 2 * vz ^ 2 - (k ^ 2 + aMs2) * vs ^ 2)
def vzVelocityFromMomentum (Hconf aRho vz vs piZ : ℝ) : ℝ :=
  piZ + Hconf * vz - aRho * vs
def vsVelocityFromMomentum (Hconf vs piS : ℝ) : ℝ := piS + Hconf * vs
noncomputable def coupledMSHamiltonian
    (Hconf aRho k aMs2 vz piZ vs piS : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (piZ ^ 2 + piS ^ 2) + Hconf * (vz * piZ + vs * piS) -
  aRho * vs * piZ + (1 / 2 : ℝ) * k ^ 2 * vz ^ 2 +
  (1 / 2 : ℝ) * (k ^ 2 + aMs2) * vs ^ 2

theorem curvature_momentum_identity (Hconf aRho vz vs piZ : ℝ) :
    vzVelocityFromMomentum Hconf aRho vz vs piZ - Hconf * vz + aRho * vs = piZ := by
  unfold vzVelocityFromMomentum; ring

theorem entropy_momentum_identity (Hconf vs piS : ℝ) :
    vsVelocityFromMomentum Hconf vs piS - Hconf * vs = piS := by
  unfold vsVelocityFromMomentum; ring

theorem coupledMS_legendre_transform
    (Hconf aRho k aMs2 vz piZ vs piS : ℝ) :
    let vzDot := vzVelocityFromMomentum Hconf aRho vz vs piZ
    let vsDot := vsVelocityFromMomentum Hconf vs piS
    piZ * vzDot + piS * vsDot - coupledMSLagrangian Hconf aRho k aMs2 vz vzDot vs vsDot =
      coupledMSHamiltonian Hconf aRho k aMs2 vz piZ vs piS := by
  simp [vzVelocityFromMomentum, vsVelocityFromMomentum, coupledMSLagrangian, coupledMSHamiltonian]
  ring

end Mukanov

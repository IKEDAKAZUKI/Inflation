import Inflation.Bosonic.WeylGraphRecovery
import Inflation.Bosonic.AffineCovarianceTransport

/-! An all-direction intertwining of the original bounded Weyl operators
implies affine transport of the original unbounded quadrature graphs.
The mixed-state energy and covariance follow from the affine transport theorem.
The implementer is an actual supplied unitary. Model-specific construction
of the general MS/QSI implementer remains a separate obligation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace

def jointWeylPullback
    (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ)
    (a : JointQuadratureDirection) : JointQuadratureDirection :=
  fun j => ∑ i, a i * S i j

lemma joint_weyl_pullback_coordinate
    (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ)
    (i : TwoModeQuadratureIndex) (t : ℝ) :
    jointWeylPullback S (t • quadratureDirection i) = t • S i := by
  funext j
  simp [jointWeylPullback, quadratureDirection, Pi.smul_apply, smul_eq_mul]

/-- The all-direction Weyl law supplies the quadrature graph action on
 every vector of the common quadrature domain. -/
theorem unitary_graph_action_of_weyl_intertwining
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ)
    (b : TwoModeQuadratureIndex → ℝ)
    (hW : ∀ (a : JointQuadratureDirection) (x : FockSpace (ℕ × ℕ)),
      jointWeyl a (U x) =
        Complex.exp (Complex.I * ((∑ i, a i * b i : ℝ) : ℂ)) •
          U (jointWeyl (jointWeylPullback S a) x))
    (x : FockSpace (ℕ × ℕ))
    (R : TwoModeQuadratureIndex → FockSpace (ℕ × ℕ))
    (hR : ∀ i, HasQuadratureImage i x (R i)) (i : TwoModeQuadratureIndex) :
    HasQuadratureImage i (U x)
      (U ((∑ j, (S i j : ℂ) • R j) + (b i : ℂ) • x)) := by
  apply quadrature_graph_of_weyl_derivative i
  have hf := ((U : FockSpace (ℕ × ℕ) →L[ℂ] FockSpace (ℕ × ℕ)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (joint_weyl_common_generator (S i) x R hR)
  have hp : HasDerivAt
      (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ) * (b i : ℂ)))
      (Complex.I * (b i : ℂ)) 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul
      Complex.I |>.mul_const (b i : ℂ)).cexp
  have hprod := hp.smul hf
  have hfun : (fun t : ℝ => jointWeyl (t • quadratureDirection i) (U x)) =
      fun t : ℝ => Complex.exp (Complex.I * (t : ℂ) * (b i : ℂ)) •
        U (jointWeyl (t • S i) x) := by
    funext t
    rw [hW, joint_weyl_pullback_coordinate]
    simp [quadratureDirection, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc]
  rw [hfun]
  convert! hprod using 1
  simp only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.coe_coe,
    zero_smul, joint_weyl_zero, ContinuousLinearMap.id_apply, Complex.ofReal_zero,
    mul_zero, zero_mul, Complex.exp_zero, one_smul, map_smul, map_add,
    smul_add, smul_smul]
  simp only [one_mul]
  rfl

/-- For an actual unitary with the original all-direction Weyl action,
finite output energy and the same output's full covariance are conclusions.
Input mixedness and non-Gaussianity are unrestricted. -/
theorem unitary_weyl_finite_energy_covariance
    (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator)
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ)
    (b : TwoModeQuadratureIndex → ℝ)
    (hW : ∀ (a : JointQuadratureDirection) (x : FockSpace (ℕ × ℕ)),
      jointWeyl a (U x) =
        Complex.exp (Complex.I * ((∑ i, a i * b i : ℝ) : ℂ)) •
          U (jointWeyl (jointWeylPullback S a) x)) :
    HasFiniteFockEnergy (fockUnitaryDensity U rho).operator ∧
      HasFockCovariance (fockUnitaryDensity U rho).operator
        (affineQuadratureMean S b (densityQuadratureMean rho he))
        (transportedFockCovariance S (finiteEnergyCovariance rho he)) := by
  exact unitary_affine_finite_energy_covariance rho he U S b
    (unitary_graph_action_of_weyl_intertwining U S b hW)

end Inflation.Bosonic

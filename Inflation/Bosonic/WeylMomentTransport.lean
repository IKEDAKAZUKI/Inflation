import Inflation.Analysis.GaussianQuadraticLimits
import Inflation.Bosonic.JointMomentForms
import Inflation.Bosonic.WeylDomainFromBounds

/-! Original finite-energy domains from bounded Gaussian characteristic transport.
The same output density is retained. The input may be mixed and non-Gaussian;
no rank, output moment, or regularized-output convergence premise is introduced. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Inflation.Bosonic
open FockTraceClass Filter Topology

lemma density_gaussian_weyl_line (rho sigma : FockDensity (ℕ × ℕ)) (K N : JointPhaseMatrix)
    (hW : ∀ a : JointQuadratureDirection, densityWeylCharacteristic sigma a =
      Complex.exp ((-jointQuadraticForm N a/2 : ℝ):ℂ)*
        densityWeylCharacteristic rho (jointWeylPullback K a)) (a : JointQuadratureDirection) (t : ℝ) :
    densityWeylCharacteristic sigma (t • a) =
      Complex.exp ((-jointQuadraticForm N a*t^2/2 : ℝ):ℂ)*
        densityWeylCharacteristic rho (t • jointWeylPullback K a) := by
  rw [hW,joint_quadratic_form_smul,joint_weyl_pullback_smul]
  congr 2
  push_cast
  ring

lemma density_gaussian_weyl_real_line (rho sigma : FockDensity (ℕ × ℕ)) (K N : JointPhaseMatrix)
    (hW : ∀ a : JointQuadratureDirection, densityWeylCharacteristic sigma a =
      Complex.exp ((-jointQuadraticForm N a/2 : ℝ):ℂ)*
        densityWeylCharacteristic rho (jointWeylPullback K a)) (a : JointQuadratureDirection) (t : ℝ) :
    (densityWeylCharacteristic sigma (t • a)).re =
      Real.exp (-jointQuadraticForm N a*t^2/2)*
        (densityWeylCharacteristic rho (t • jointWeylPullback K a)).re := by
  rw [density_gaussian_weyl_line rho sigma K N hW]
  simp only [← Complex.ofReal_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

/-- Finite limits of the SAME output's bounded difference quotients are derived. -/
theorem transported_density_quadratic_limit (rho sigma : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (K N : JointPhaseMatrix)
    (hW : ∀ a : JointQuadratureDirection, densityWeylCharacteristic sigma a =
      Complex.exp ((-jointQuadraticForm N a/2 : ℝ):ℂ)*
        densityWeylCharacteristic rho (jointWeylPullback K a)) (a : JointQuadratureDirection) :
    Tendsto (fun t : ℝ => 2*(1-(densityWeylCharacteristic sigma (t • a)).re)/t^2)
      (𝓝[≠] 0)
      (𝓝 (fockHSSquare (densityRawDirection rho he (jointWeylPullback K a))+jointQuadraticForm N a)) := by
  simp_rw [density_gaussian_weyl_real_line rho sigma K N hW]
  exact gaussian_product_quadratic_limit (jointQuadraticForm N a) _ _
    (finite_energy_weyl_quadratic_limit rho he (jointWeylPullback K a))

/-- Recover the original unbounded output domain from bounded Weyl limits.
The domain conclusion concerns sigma itself, with no limiting sequence of states. -/
theorem transported_density_finite_energy (rho sigma : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (K N : JointPhaseMatrix)
    (hW : ∀ a : JointQuadratureDirection, densityWeylCharacteristic sigma a =
      Complex.exp ((-jointQuadraticForm N a/2 : ℝ):ℂ)*
        densityWeylCharacteristic rho (jointWeylPullback K a)) : HasFiniteFockEnergy sigma.operator := by
  apply finite_energy_of_weyl_quadratic_limits sigma
    (fun i => fockHSSquare (densityRawDirection rho he (jointWeylPullback K (quadratureDirection i)))+
      jointQuadraticForm N (quadratureDirection i))
  intro i
  exact transported_density_quadratic_limit rho sigma he K N hW (quadratureDirection i)

/-- The first derivative is evaluated using the already controlled input domain. -/
theorem transported_density_first_derivative (rho sigma : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (K N : JointPhaseMatrix)
    (hW : ∀ a : JointQuadratureDirection, densityWeylCharacteristic sigma a =
      Complex.exp ((-jointQuadraticForm N a/2 : ℝ):ℂ)*
        densityWeylCharacteristic rho (jointWeylPullback K a)) (a : JointQuadratureDirection) :
    HasDerivAt (fun t : ℝ => densityWeylCharacteristic sigma (t • a))
      (Complex.I*((∑ i, jointWeylPullback K a i*densityQuadratureMean rho he i : ℝ):ℂ)) 0 := by
  have hi := finite_energy_weyl_characteristic_derivative rho he (jointWeylPullback K a)
  rw [density_raw_direction_mean] at hi
  have hd := (gaussian_factor_complex_derivative_zero (jointQuadraticForm N a)).mul hi
  have heq : (fun t : ℝ => densityWeylCharacteristic sigma (t • a)) =
      fun t => Complex.exp ((-jointQuadraticForm N a*t^2/2 : ℝ):ℂ)*
        densityWeylCharacteristic rho (t • jointWeylPullback K a) := by
    funext t
    exact density_gaussian_weyl_line rho sigma K N hW a t
  rw [heq]
  convert! hd using 1 <;> simp

end Inflation.Bosonic

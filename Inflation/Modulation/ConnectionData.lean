import Inflation.Modulation.RowOperations
import Inflation.Modulation.GammaConnection

/-! Connection data for a physical fundamental matrix. The endpoint coefficient,
adjoint normalization, and late row retain their common model dependence. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Features Filter Topology Set
open scoped Matrix.Norms.L2Operator

/-- A nonzero late row and its normalized ultraviolet Gram limits. -/
structure ConnectionData (r : ℝ) (W : ℝ → Mat4) where
  lateVector : Row4
  endpointCoefficient : ℂ
  normalization : ℝ
  lateVector_ne_zero : lateVector ≠ 0
  endpoint_ne_zero : endpointCoefficient ≠ 0
  normalization_ne_zero : normalization ≠ 0
  late_row : Tendsto (fun ell => ell • observeRow (W ell)) (𝓝[>] (0 : ℝ)) (𝓝 lateVector)
  mass_asymptotic : Tendsto
    (fun t => rowMass (normalization • dualRow lateVector W t)) atTop
    (𝓝 (8*(‖connectionPlus endpointCoefficient r‖^2+‖connectionMinus endpointCoefficient r‖^2)))
  determinant_asymptotic : Tendsto
    (fun t => rowDet (normalization • dualRow lateVector W t)) atTop
    (𝓝 (4*(‖connectionPlus endpointCoefficient r‖^2-‖connectionMinus endpointCoefficient r‖^2)))

end Inflation.Modulation

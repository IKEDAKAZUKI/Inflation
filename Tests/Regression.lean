import Inflation

/-! Boundary cases and identities used by the channel and ultraviolet APIs. -/
noncomputable section
set_option autoImplicit false
namespace InflationTests
open Inflation Inflation.Bosonic Inflation.Bosonic.FockTraceClass MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- The equality boundary includes arbitrary nonzero rank-one responses. -/
theorem rank_one_boundary (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical)
    (hzero : Matrix.det Phi.X = 0) (_hnonzero : Phi.X ≠ 0)
    (κ : Type) (rho : FockTraceClass (ℕ × κ)) (hrho : IsDensity rho) :
    IsSeparable (C.tensor κ rho) :=
  Inflation.Bosonic.original_nonpositive_response_all_reference_separable C Phi hC hCP hzero.le κ rho hrho

/-- A zero response is an actual reset on every complex trace-class input. -/
theorem zero_response_reset (C : FockChannel ℕ ℕ) (Y : Mat2)
    (hC : ActualGaussianWeylLaw C 0 Y) (T : FockTraceClass ℕ) :
    C.map T = trace T • C.map numberVacuum := actual_zero_gaussian_replacer C Y hC T

/-- The error function is the exact sum of the three specified tails. -/
theorem exact_tail_sum (d : UltravioletData) (t : ℝ) :
    d.epsUV t =
      sSup ((fun z => ‖improperIntegralAtTop d.coefficients.KoscRot z‖) '' Ici t) +
      (∫ u in Ici t, ‖d.Krem u‖) + (∫ u in Ici t, |d.r u-d.rInf|/u) := rfl

/-- Boundary modes are specified without a proposed covariance or solution. -/
theorem independent_bd_boundary (d : UVKernelData) (M : ℝ → PositiveModes) :
    GeneralUVPositiveFrequencyBoundary d M ↔
      LocallyACPositiveModes M ∧
      (∀ᵐ x, 0<x → HasDerivAt M (complexify4 (d.rawGenerator x)*M x) x) ∧
      Tendsto (fun x => complexify4 ((d.rawFrame x)⁻¹)*M x) atTop (𝓝 positiveFrequencyFrame) := Iff.rfl

/-- The logarithmic preparation period depends on the limiting coupling. -/
theorem logarithmic_period (r t : ℝ) : periodShift r t = t*Real.exp (2*Real.pi/|r|) := rfl

end InflationTests

import Mukanov.Bosonic.SharpBoundaryExample

/-! Original rank-one equality-boundary regression, including its exact
Gaussian parameters and its distinction from coherent measurement noise. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open FockTraceClass

/-- This example has the original X=diag(1,0) and Y=I/2 exactly. -/
theorem sharp_boundary_exact_gaussian_parameters :
    ActualGaussianWeylLaw sharpBoundaryChannel (columnResponse sharpBoundaryVector)
      ((1/2:ℝ) • (1 : Mat2)) ∧
      Matrix.det ((1/2:ℝ) • (1 : Mat2))=(1/4:ℝ) ∧
      Matrix.det (columnResponse sharpBoundaryVector)=0 ∧
      columnResponse sharpBoundaryVector ≠ 0 := by
  refine ⟨sharp_gaussian_core_weyl sharpBoundaryVector,?_,sharp_boundary_response⟩
  norm_num [Matrix.det_smul]

/-- Direct coherent measurement at the same response has additional noise. -/
theorem sharp_boundary_noise_differs_from_coherent :
    coherentGaussianNoise (columnResponse sharpBoundaryVector) ≠ ((1/2:ℝ) • (1 : Mat2)) := by
  intro h
  have he := congrArg (fun M : Mat2 => M 0 0) h
  norm_num [coherentGaussianNoise,columnResponse,sharpBoundaryVector,
    Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two] at he

/-- The same actual equality-boundary channel is EB and retains input dependence. -/
theorem sharp_boundary_complete_regression :
    ActualGaussianWeylLaw sharpBoundaryChannel (columnResponse sharpBoundaryVector)
      ((1/2:ℝ) • (1 : Mat2)) ∧
    Matrix.det ((1/2:ℝ) • (1 : Mat2))=(1/4:ℝ) ∧
    Matrix.det (columnResponse sharpBoundaryVector)=0 ∧
    columnResponse sharpBoundaryVector ≠ 0 ∧
    sharpBoundaryChannel.IsEntanglementBreaking ∧
    IsDensity sharpBoundaryInput ∧
    sharpBoundaryChannel.map sharpBoundaryInput ≠ sharpBoundaryChannel.map numberVacuum :=
  ⟨sharp_boundary_exact_gaussian_parameters.1,sharp_boundary_exact_gaussian_parameters.2.1,
    sharp_boundary_response.1,sharp_boundary_response.2,sharp_boundary_eb_and_not_reset.1,
    sharp_boundary_input_density,sharp_boundary_not_reset⟩

/-- Literal original response matrix fixes the independent boundary test. -/
theorem sharp_boundary_literal_response :
    columnResponse sharpBoundaryVector = !![(1:ℝ),0;0,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [columnResponse,sharpBoundaryVector]

end Mukanov.Bosonic

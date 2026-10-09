import Mukanov.FiniteTurn.CellPointEnclosure
import Mukanov.FiniteTurn.OriginalCellChain
import Mukanov.Bosonic.FiniteTurnIntervalObservables
import Mukanov.FiniteTurn.Cells.Batch06
import Mukanov.FiniteTurn.Cells.Batch14
import Mukanov.FiniteTurn.Cells.Batch16
import Mukanov.FiniteTurn.Cells.Batch19

/-! Explicit finite enclosures at the original initial and replacement times,
two rational root brackets, and the exact N_f=6 endpoint. Every numeric claim
is checked by kernel reduction. No floating-point result is used as a proof. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
namespace Mukanov
open Bosonic

def originalPointError : ℚ := 1/10^11

def originalInitialTimeInterval : DyadicInterval := ⟨(-54686378600876405789911309135/9903520314283042199192993792:ℚ),(-6999856460912179941108647569279/1267650600228229401496703205376:ℚ)⟩

def originalReplacementTimeInterval : DyadicInterval := ⟨(-3797794822777374330518221105385/1267650600228229401496703205376:ℚ),(-474724352847171791314777638173/158456325028528675187087900672:ℚ)⟩

theorem original_initial_time_checked : OriginalPreparationTimeCheck 250 originalInitialTimeInterval := by decide +kernel

theorem original_replacement_time_checked : OriginalPreparationTimeCheck 20 originalReplacementTimeInterval := by decide +kernel

def originalRootOneLower : ℚ := (-575/2048:ℚ)

def originalRootOneUpper : ℚ := (-1149/4096:ℚ)

def originalRootTwoLower : ℚ := (4075/4096:ℚ)

def originalRootTwoUpper : ℚ := (1019/1024:ℚ)

def originalRootOneInterval : DyadicInterval := ⟨originalRootOneLower,originalRootOneUpper⟩

def originalRootTwoInterval : DyadicInterval := ⟨originalRootTwoLower,originalRootTwoUpper⟩

def initialFrameInterval : MatrixInterval := originalCell0192.solutionInterval (originalInitialTimeInterval) originalPointError

theorem initial_time_in_cell : originalCell0192.left ≤ (originalInitialTimeInterval).lo ∧ (originalInitialTimeInterval).hi ≤ originalCell0192.right := by decide +kernel

def replacementFrameInterval : MatrixInterval := originalCell0473.solutionInterval (originalReplacementTimeInterval) originalPointError

theorem replacement_time_in_cell : originalCell0473.left ≤ (originalReplacementTimeInterval).lo ∧ (originalReplacementTimeInterval).hi ≤ originalCell0473.right := by decide +kernel

def root_one_lowerFrameInterval : MatrixInterval := originalCell0517.solutionInterval (DyadicInterval.point originalRootOneLower) originalPointError

theorem root_one_lower_time_in_cell : originalCell0517.left ≤ (DyadicInterval.point originalRootOneLower).lo ∧ (DyadicInterval.point originalRootOneLower).hi ≤ originalCell0517.right := by decide +kernel

def root_one_upperFrameInterval : MatrixInterval := originalCell0517.solutionInterval (DyadicInterval.point originalRootOneUpper) originalPointError

theorem root_one_upper_time_in_cell : originalCell0517.left ≤ (DyadicInterval.point originalRootOneUpper).lo ∧ (DyadicInterval.point originalRootOneUpper).hi ≤ originalCell0517.right := by decide +kernel

def root_two_lowerFrameInterval : MatrixInterval := originalCell0537.solutionInterval (DyadicInterval.point originalRootTwoLower) originalPointError

theorem root_two_lower_time_in_cell : originalCell0537.left ≤ (DyadicInterval.point originalRootTwoLower).lo ∧ (DyadicInterval.point originalRootTwoLower).hi ≤ originalCell0537.right := by decide +kernel

def root_two_upperFrameInterval : MatrixInterval := originalCell0537.solutionInterval (DyadicInterval.point originalRootTwoUpper) originalPointError

theorem root_two_upper_time_in_cell : originalCell0537.left ≤ (DyadicInterval.point originalRootTwoUpper).lo ∧ (DyadicInterval.point originalRootTwoUpper).hi ≤ originalCell0537.right := by decide +kernel

def root_one_windowFrameInterval : MatrixInterval := originalCell0517.solutionInterval (originalRootOneInterval) originalPointError

theorem root_one_window_time_in_cell : originalCell0517.left ≤ (originalRootOneInterval).lo ∧ (originalRootOneInterval).hi ≤ originalCell0517.right := by decide +kernel

def root_two_windowFrameInterval : MatrixInterval := originalCell0537.solutionInterval (originalRootTwoInterval) originalPointError

theorem root_two_window_time_in_cell : originalCell0537.left ≤ (originalRootTwoInterval).lo ∧ (originalRootTwoInterval).hi ≤ originalCell0537.right := by decide +kernel

def finalFrameInterval : MatrixInterval := originalCell0617.solutionInterval (DyadicInterval.point 6) originalPointError

theorem final_time_in_cell : originalCell0617.left ≤ (DyadicInterval.point 6).lo ∧ (DyadicInterval.point 6).hi ≤ originalCell0617.right := by decide +kernel

theorem original_cell_0192_error_checked :
    finiteCellPropagatorBound originalCell0192*
      (4*cellResidualTolerance*(originalCell0192.right+6)) ≤ originalPointError := by decide +kernel

theorem original_cell_0473_error_checked :
    finiteCellPropagatorBound originalCell0473*
      (4*cellResidualTolerance*(originalCell0473.right+6)) ≤ originalPointError := by decide +kernel

theorem original_cell_0517_error_checked :
    finiteCellPropagatorBound originalCell0517*
      (4*cellResidualTolerance*(originalCell0517.right+6)) ≤ originalPointError := by decide +kernel

theorem original_cell_0537_error_checked :
    finiteCellPropagatorBound originalCell0537*
      (4*cellResidualTolerance*(originalCell0537.right+6)) ≤ originalPointError := by decide +kernel

theorem original_cell_0617_error_checked :
    finiteCellPropagatorBound originalCell0617*
      (4*cellResidualTolerance*(originalCell0617.right+6)) ≤ originalPointError := by decide +kernel

def root_one_lowerResponseInterval : DyadicInterval := (certificateReplacementInterval root_one_lowerFrameInterval replacementFrameInterval).blockDet cellBits 0

def root_one_upperResponseInterval : DyadicInterval := (certificateReplacementInterval root_one_upperFrameInterval replacementFrameInterval).blockDet cellBits 0

def root_two_lowerResponseInterval : DyadicInterval := (certificateReplacementInterval root_two_lowerFrameInterval replacementFrameInterval).blockDet cellBits 0

def root_two_upperResponseInterval : DyadicInterval := (certificateReplacementInterval root_two_upperFrameInterval replacementFrameInterval).blockDet cellBits 0

def finalResponseInterval : DyadicInterval := (certificateReplacementInterval finalFrameInterval replacementFrameInterval).blockDet cellBits 0

def root_oneSlopeInterval : DyadicInterval :=
  (certificateReplacementInterval root_one_windowFrameInterval replacementFrameInterval).responseSlope cellBits

def root_twoSlopeInterval : DyadicInterval :=
  (certificateReplacementInterval root_two_windowFrameInterval replacementFrameInterval).responseSlope cellBits

def originalEnvironmentDetInterval : DyadicInterval :=
  (certificateCovarianceInterval (certificateReferenceInterval replacementFrameInterval initialFrameInterval)).blockDet cellBits 1

theorem original_root_one_lower_positive : (1/100000:ℚ) ≤ root_one_lowerResponseInterval.lo := by decide +kernel

theorem original_root_one_upper_negative : root_one_upperResponseInterval.hi ≤ (-1/20000:ℚ) := by decide +kernel

theorem original_root_two_lower_negative : root_two_lowerResponseInterval.hi ≤ (-1/25000:ℚ) := by decide +kernel

theorem original_root_two_upper_positive : (1/25000:ℚ) ≤ root_two_upperResponseInterval.lo := by decide +kernel

theorem original_final_response_checked : (3/10:ℚ) ≤ finalResponseInterval.lo ∧ finalResponseInterval.hi ≤ (31/100:ℚ) := by decide +kernel

theorem original_environment_determinant_checked : originalEnvironmentDetInterval.hi ≤ (9/25:ℚ) := by decide +kernel

theorem original_root_one_slope_checked : root_oneSlopeInterval.hi ≤ (-3/100:ℚ) := by decide +kernel

theorem original_root_two_slope_checked : (3/10:ℚ) ≤ root_twoSlopeInterval.lo := by decide +kernel

theorem original_root_brackets_ordered : originalRootOneLower < originalRootOneUpper ∧ originalRootOneUpper < originalRootTwoLower ∧ originalRootTwoLower < originalRootTwoUpper := by decide +kernel

def originalFinalCurvatureDetInterval : DyadicInterval :=
  (certificateCovarianceInterval (certificateReferenceInterval finalFrameInterval initialFrameInterval)).blockDet cellBits 0

theorem original_final_curvature_det_checked :
    (1564/1000:ℚ) ≤ originalFinalCurvatureDetInterval.lo ∧
      originalFinalCurvatureDetInterval.hi ≤ (1565/1000:ℚ) := by decide +kernel

end Mukanov

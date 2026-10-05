import Mukanov.Bosonic.RankOneGaussian

/-! A nonzero rank-one channel at the pure-noise boundary is EB and retains
classical input dependence. This distinguishes the sharp case from a reset. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open FockTraceClass
open scoped ComplexOrder

def sharpBoundaryVector : Fin 2 → ℝ := ![1,0]
def sharpBoundaryChannel : FockChannel ℕ ℕ := sharpGaussianCore sharpBoundaryVector

def sharpBoundaryInput : FockTraceClass ℕ :=
  rankOneOp (sharpCoherentOutput sharpBoundaryVector 1) (sharpCoherentOutput sharpBoundaryVector 1)

theorem sharp_boundary_input_density : IsDensity sharpBoundaryInput := by
  exact ⟨rank_one_nonneg _,by simp [sharpBoundaryInput,rankOneOp_trace,sharp_coherent_output_norm]⟩

theorem sharp_boundary_response : Matrix.det (columnResponse sharpBoundaryVector)=0 ∧
    columnResponse sharpBoundaryVector ≠ 0 := by
  constructor
  · norm_num [columnResponse,sharpBoundaryVector,Matrix.det_fin_two]
  · intro h
    have hx := congrArg (fun M : OnePhaseMatrix => M 0 0) h
    norm_num [columnResponse,sharpBoundaryVector] at hx

lemma sharp_boundary_pullback (t : ℝ) :
    oneWeylPullback (columnResponse sharpBoundaryVector) (positionWeylParameter t)=positionWeylParameter t := by
  rw [column_response_pullback]
  simp [responseScalar,sharpBoundaryVector,positionWeylParameter]

lemma sharp_boundary_phase : positionPhase (responseScalar sharpBoundaryVector (positionWeylParameter Real.pi)) 1 = -1 := by
  simp [positionPhase,responseScalar,sharpBoundaryVector,positionWeylParameter,Complex.exp_pi_mul_I]

/-- A bounded Weyl observable separates two actual output density operators. -/
theorem sharp_boundary_not_reset :
    sharpBoundaryChannel.map sharpBoundaryInput ≠ sharpBoundaryChannel.map numberVacuum := by
  intro he
  let xi := positionWeylParameter Real.pi
  have h := congrArg (fun T : FockTraceClass ℕ => boundedPairing (weyl xi) T) he
  change boundedPairing (weyl xi) ((sharpGaussianCore sharpBoundaryVector).map
      (rankOneOp (sharpCoherentOutput sharpBoundaryVector 1) (sharpCoherentOutput sharpBoundaryVector 1))) =
    boundedPairing (weyl xi) ((sharpGaussianCore sharpBoundaryVector).map (rankOneOp (ket 0) (ket 0))) at h
  rw [sharp_gaussian_dyad_pairing,sharp_gaussian_dyad_pairing,sharp_boundary_pullback] at h
  have hc := sharp_coherent_output_weyl sharpBoundaryVector 1 xi
  rw [trace_pairing_rank_one_image,sharp_boundary_phase] at hc
  rw [hc,weyl_vacuum_expectation] at h
  have hn := mul_left_cancel₀ (Complex.exp_ne_zero ((-‖xi‖^2/4:ℝ):ℂ)) h
  have bad : (-1:ℂ)=1 := mul_left_cancel₀ (Complex.exp_ne_zero ((-‖xi‖^2/4:ℝ):ℂ)) (by simpa only [mul_one] using hn)
  norm_num at bad

/-- EB is compatible with the nonzero classical response at the singular boundary. -/
theorem sharp_boundary_eb_and_not_reset :
    sharpBoundaryChannel.IsEntanglementBreaking ∧
      sharpBoundaryChannel.map sharpBoundaryInput ≠ sharpBoundaryChannel.map numberVacuum :=
  ⟨sharp_gaussian_core_eb sharpBoundaryVector,sharp_boundary_not_reset⟩

end Mukanov.Bosonic

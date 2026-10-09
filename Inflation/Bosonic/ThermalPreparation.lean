import Inflation.Bosonic.VacuumOutputEnergy
import Inflation.Bosonic.LossAmplifierParameters

/-! Actual centered thermal density from the original vacuum amplifier. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open FockTraceClass

lemma thermal_gain_range (nu : ℝ) (hnu : 1/2 ≤ nu) : 1 ≤ nu+1/2 := by linarith

def thermalPreparationChannel (nu : ℝ) (hnu : 1/2 ≤ nu) : FockChannel ℕ ℕ :=
  vacuumAmplifier (gainSqueezingParameter (nu+1/2))
    (gain_squeezing_parameter_range _ (thermal_gain_range nu hnu)).1
    (gain_squeezing_parameter_range _ (thermal_gain_range nu hnu)).2

def thermalPreparation (nu : ℝ) (hnu : 1/2 ≤ nu) : FockDensity ℕ where
  operator := ((thermalPreparationChannel nu hnu).map numberVacuum).val
  traceClass := ((thermalPreparationChannel nu hnu).map numberVacuum).property
  positive := ((thermalPreparationChannel nu hnu).map_density numberVacuum number_vacuum_density).1
  trace_one := ((thermalPreparationChannel nu hnu).map_density numberVacuum number_vacuum_density).2

theorem thermal_preparation_finite_energy (nu : ℝ) (hnu : 1/2 ≤ nu) :
    HasFiniteOneModeEnergy (thermalPreparation nu hnu).operator :=
  channel_vacuum_output_finite_energy _ _ _ (vacuum_amplifier_joint_moment_law _ _ _)

lemma number_vacuum_weyl (xi : WeylSpace) :
    fockTrace (numberVacuum.val * weyl xi) = Complex.exp ((-‖xi‖^2/4 : ℝ):ℂ) := by
  rw [← trace_cyclic]
  change boundedPairing (weyl xi) (rankOneOp (ket 0) (ket 0)) = _
  rw [trace_pairing_rank_one_image]
  exact weyl_vacuum_expectation xi

theorem thermal_preparation_weyl (nu : ℝ) (hnu : 1/2 ≤ nu) (xi : WeylSpace) :
    fockTrace ((thermalPreparation nu hnu).operator * weyl xi) =
      Complex.exp ((-nu*‖xi‖^2/2 : ℝ):ℂ) := by
  change fockTrace (((vacuumAmplifier (gainSqueezingParameter (nu+1/2)) _ _).map numberVacuum).val * weyl xi) = _
  rw [vacuum_amplifier_weyl_law,number_vacuum_weyl,← Complex.exp_add]
  have hG := thermal_gain_range nu hnu
  have hs := gain_squeezing_scale_square (nu+1/2) hG
  have hn := gain_squeezing_noise (nu+1/2) hG
  have he : ‖squeezingScale (gainSqueezingParameter (nu+1/2)) • xi‖^2 = (nu+1/2)*‖xi‖^2 := by
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hs]
  rw [he,hn]
  congr 1
  push_cast
  ring

theorem thermal_preparation_half :
    ofDensity (thermalPreparation (1/2) (le_refl _)) = numberVacuum := by
  apply actual_weyl_characteristic_injective
  funext xi
  change fockTrace ((thermalPreparation (1/2) (le_refl _)).operator * weyl xi) =
    fockTrace (numberVacuum.val * weyl xi)
  rw [thermal_preparation_weyl,number_vacuum_weyl]
  congr 1
  push_cast
  ring

end Inflation.Bosonic

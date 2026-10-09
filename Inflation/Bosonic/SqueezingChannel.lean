import Inflation.Bosonic.SqueezingWeyl

/-! Actual reduced channels obtained from the constructed two-mode squeezer.
The environment density is an actual input state. The vacuum specialization
constructs a quantum-limited amplifier on all trace-class inputs. General MS
reference evolution and its output energy/covariance remain separate tasks. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open FockTraceClass

/-- Environment insertion and partial trace for the prepared dilation. -/
def squeezingDilation (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1)
    (sigma : FockTraceClass ℕ) (hsigma : IsDensity sigma) : FockChannel ℕ ℕ :=
  preparedDilation (twoModeSqueezing lam h0 h1) sigma hsigma

set_option maxHeartbeats 800000 in
/-- The unitary observable identity is a theorem here, not a premise. -/
theorem squeezing_dilation_displacement_law (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1)
    (sigma : FockTraceClass ℕ) (hsigma : IsDensity sigma)
    (T : FockTraceClass ℕ) (a : ℂ) :
    boundedPairing (displacement a) ((squeezingDilation lam h0 h1 sigma hsigma).map T) =
      boundedPairing (displacement ((squeezingScale lam : ℂ) * a)) T *
        boundedPairing (displacement (-(squeezingScale lam : ℂ) * (lam : ℂ) * star a)) sigma := by
  have hd (S : FockTraceClass (ℕ × ℕ)) :
      boundedPairing (displacement a) (partialTrace S) =
        boundedPairing (fockTensorOperator (displacement a) (1 : FockOperator ℕ)) S := by
    rw [fock_tensor_one, bounded_pairing_apply, bounded_pairing_apply]
    exact partial_trace_duality (displacement a) S
  rw [squeezingDilation, prepared_dilation_map]
  rw [hd]
  have hz : fockTensorOperator (displacement a) (1 : FockOperator ℕ) =
      jointDisplacement a 0 := by
    simp only [jointDisplacement, displacement_zero, ContinuousLinearMap.one_def]
  rw [hz, two_mode_squeezing_trace_law]
  simp only [squeezingAmplitude, Prod.fst, Prod.snd, star_zero, mul_zero, add_zero,
    zero_add, Complex.ofReal_neg]
  rw [jointDisplacement, density_insertion_tensor_pairing sigma hsigma]
  congr 2
  congr 1
  ring

/-- The original number-basis vacuum as a trace-class density. -/
def numberVacuum : FockTraceClass ℕ := rankOneOp (ket 0) (ket 0)

lemma number_vacuum_density : IsDensity numberVacuum := by
  refine ⟨rank_one_nonneg (ket 0), ?_⟩
  simp [numberVacuum, rankOneOp_trace]

lemma number_vacuum_displacement (a : ℂ) :
    boundedPairing (displacement a) numberVacuum = Complex.exp (-star a * a / 2) := by
  rw [numberVacuum, trace_pairing_rank_one_image, displacement_vacuum,
    inner_smul_right, ket_inner]
  simp [displacementMultiplier, exponentialCoefficient]

/-- An actual all-reference amplifier, constructed from its Hilbert dilation. -/
def vacuumAmplifier (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) : FockChannel ℕ ℕ :=
  squeezingDilation lam h0 h1 numberVacuum number_vacuum_density

/-- The all-input characteristic law has the original Weyl sign and vacuum factor. -/
theorem vacuum_amplifier_weyl_law (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1)
    (T : FockTraceClass ℕ) (xi : WeylSpace) :
    fockTrace (((vacuumAmplifier lam h0 h1).map T).val * weyl xi) =
      Complex.exp (((-(squeezingScale lam * lam) ^ 2 * ‖xi‖ ^ 2 / 4 : ℝ) : ℂ)) *
        fockTrace (T.val * weyl (squeezingScale lam • xi)) := by
  change actualWeylCharacteristic ((vacuumAmplifier lam h0 h1).map T) xi =
    _ * actualWeylCharacteristic T (squeezingScale lam • xi)
  rw [actual_weyl_characteristic_pairing, actual_weyl_characteristic_pairing]
  change boundedPairing (displacement (weylAmplitude xi))
    ((squeezingDilation lam h0 h1 numberVacuum number_vacuum_density).map T) =
    _ * boundedPairing (displacement (weylAmplitude (squeezingScale lam • xi))) T
  rw [squeezing_dilation_displacement_law, number_vacuum_displacement,
    weyl_amplitude_real_smul]
  have he : -star (-(squeezingScale lam : ℂ) * (lam : ℂ) * star (weylAmplitude xi)) *
      (-(squeezingScale lam : ℂ) * (lam : ℂ) * star (weylAmplitude xi)) / 2 =
      (((-(squeezingScale lam * lam) ^ 2 * ‖xi‖ ^ 2 / 4 : ℝ) : ℂ)) := by
    simp only [star_mul, star_neg, star_star, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    have ha := weyl_amplitude_square xi
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.star_def] at *
    linear_combination -(squeezingScale lam : ℂ) ^ 2 * (lam : ℂ) ^ 2 / 2 * ha
  rw [he, mul_comm]

/-- The same amplifier acts on the same original source TMSV, with a closed law. -/
theorem vacuum_amplifier_source_tmsv_characteristic (lam : ℝ)
    (h0 : 0 ≤ lam) (h1 : lam < 1) (n : ℝ) (hn : 0 < n) (xi zeta : WeylSpace) :
    fockTrace (((vacuumAmplifier lam h0 h1).sourceTMSVOutput n hn).val *
      fockTensorOperator (weyl xi) (weyl zeta)) =
      Complex.exp (((-(squeezingScale lam * lam) ^ 2 * ‖xi‖ ^ 2 / 4 : ℝ) : ℂ)) *
        Complex.exp (tmsvDisplacementExponent (tmsvParameter n)
          (weylAmplitude (squeezingScale lam • xi)) (weylAmplitude zeta)) := by
  have h := FockChannel.source_tmsv_joint_weyl_action (vacuumAmplifier lam h0 h1)
    (fun xi => squeezingScale lam • xi)
    (fun xi => Complex.exp (((-(squeezingScale lam * lam) ^ 2 * ‖xi‖ ^ 2 / 4 : ℝ) : ℂ)))
    (vacuum_amplifier_weyl_law lam h0 h1) n hn xi zeta
  simpa only [joint_weyl_characteristic_trace, ofDensity, source_tmsv_joint_characteristic] using h

end Inflation.Bosonic

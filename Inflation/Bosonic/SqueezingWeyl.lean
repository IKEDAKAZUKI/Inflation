import Inflation.Bosonic.SqueezingUnitary
import Inflation.Bosonic.PreparedDilation

/-! Exact observable intertwining for the constructed two-mode squeezer.
The Bogoliubov action is derived from the actual unitary's coherent action. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open FockTraceClass

lemma displacement_multiplier_coherent_weight (p q : ℂ × ℂ) :
    (displacementMultiplier p.1 q.1 * displacementMultiplier p.2 q.2) *
      coherentWeight (q + p) = coherentWeight q * Complex.exp (amplitudePhase p q) := by
  simp only [displacementMultiplier, coherentWeight, amplitudeSquare, amplitudePhase,
    Prod.fst_add, Prod.snd_add, star_add, ← Complex.exp_add]
  congr 1
  ring

lemma two_mode_squeezing_intertwines_exponential (lam : ℝ)
    (h0 : 0 ≤ lam) (h1 : lam < 1) (p q : ℂ × ℂ) :
    twoModeSqueezing lam h0 h1 (jointDisplacement p.1 p.2 (jointExponential q)) =
      jointDisplacement (squeezingAmplitude (squeezingScale lam) lam p).1
        (squeezingAmplitude (squeezingScale lam) lam p).2
          (twoModeSqueezing lam h0 h1 (jointExponential q)) := by
  have hc := squeezing_scale_identity lam h0 h1
  have hcomp := congrArg (fun A : FockOperator (ℕ × ℕ) =>
      A (schmidtVector (tmsvCoefficient lam)))
    (joint_displacement_comp
      (squeezingAmplitude (squeezingScale lam) lam p).1
      (squeezingAmplitude (squeezingScale lam) lam p).2
      (squeezingAmplitude (squeezingScale lam) lam q).1
      (squeezingAmplitude (squeezingScale lam) lam q).2)
  simp only [ContinuousLinearMap.comp_apply, smul_apply] at hcomp
  rw [joint_displacement_exponential, map_smul, two_mode_squeezing_exponential,
    two_mode_squeezing_exponential]
  simp only [squeezedCoherent, map_smul, smul_smul]
  rw [hcomp, smul_smul, joint_displacement_phase_eq,
    squeezing_phase_preserved _ _ hc]
  have hadd : squeezingAmplitude (squeezingScale lam) lam (q + p) =
      squeezingAmplitude (squeezingScale lam) lam p + squeezingAmplitude (squeezingScale lam) lam q := by
    rw [squeezing_amplitude_add, add_comm]
  have hqp : (q.1 + p.1, q.2 + p.2) = q + p := rfl
  simp only [hqp]
  rw [displacement_multiplier_coherent_weight, hadd]
  rfl

/-- Equality of actual bounded maps on the full two-mode Hilbert space. -/
theorem two_mode_squeezing_intertwines (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1)
    (p : ℂ × ℂ) :
    (twoModeSqueezing lam h0 h1).toLinearIsometry.toContinuousLinearMap.comp (jointDisplacement p.1 p.2) =
      (jointDisplacement (squeezingAmplitude (squeezingScale lam) lam p).1
        (squeezingAmplitude (squeezingScale lam) lam p).2).comp
          (twoModeSqueezing lam h0 h1).toLinearIsometry.toContinuousLinearMap := by
  apply joint_operator_ext_exponential
  intro q
  exact two_mode_squeezing_intertwines_exponential lam h0 h1 p q

/-- The adjoint Heisenberg action of the constructed unitary uses the inverse B map. -/
theorem two_mode_squeezing_adjoint_displacement (lam : ℝ)
    (h0 : 0 ≤ lam) (h1 : lam < 1) (p : ℂ × ℂ) :
    (twoModeSqueezing lam h0 h1).toLinearIsometry.toContinuousLinearMap.adjoint.comp
      ((jointDisplacement p.1 p.2).comp (twoModeSqueezing lam h0 h1).toLinearIsometry.toContinuousLinearMap) =
      jointDisplacement (squeezingAmplitude (squeezingScale lam) (-lam) p).1
        (squeezingAmplitude (squeezingScale lam) (-lam) p).2 := by
  have hi := squeezing_amplitude_inverse_right (squeezingScale lam) lam
    (squeezing_scale_identity lam h0 h1) p
  have ht := two_mode_squeezing_intertwines lam h0 h1
    (squeezingAmplitude (squeezingScale lam) (-lam) p)
  rw [hi] at ht
  apply ContinuousLinearMap.ext
  intro x
  have hx := congrArg (fun A : FockOperator (ℕ × ℕ) => A x) ht
  simp only [ContinuousLinearMap.comp_apply] at hx
  have hleft :
      (twoModeSqueezing lam h0 h1).toLinearIsometry.toContinuousLinearMap.adjoint.comp
        (twoModeSqueezing lam h0 h1).toLinearIsometry.toContinuousLinearMap = 1 :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp
      (twoModeSqueezing lam h0 h1).norm_map
  change (twoModeSqueezing lam h0 h1).toLinearIsometry.toContinuousLinearMap.adjoint
    (jointDisplacement p.1 p.2
      ((twoModeSqueezing lam h0 h1).toLinearIsometry.toContinuousLinearMap x)) = _
  rw [← hx, ← ContinuousLinearMap.comp_apply, hleft, ContinuousLinearMap.one_apply]

/-- The exact trace-class characteristic action, including nonpositive complex inputs. -/
theorem two_mode_squeezing_trace_law (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1)
    (T : FockTraceClass (ℕ × ℕ)) (a b : ℂ) :
    boundedPairing (jointDisplacement a b)
      (isometryPush (twoModeSqueezing lam h0 h1).toLinearIsometry T) =
      boundedPairing
        (jointDisplacement (squeezingAmplitude (squeezingScale lam) (-lam) (a, b)).1
          (squeezingAmplitude (squeezingScale lam) (-lam) (a, b)).2) T := by
  rw [isometry_push_pairing]
  rw [two_mode_squeezing_adjoint_displacement lam h0 h1 (a, b)]

/-- Exact preparation of the original source TMSV density by a constructed unitary. -/
theorem two_mode_squeezing_prepares_source (n : ℝ) (hn : 0 < n) :
    isometryPush (twoModeSqueezing (tmsvParameter n) (tmsv_parameter_range hn).1.le
        (tmsv_parameter_range hn).2).toLinearIsometry
      (rankOneOp (ket (0, 0)) (ket (0, 0))) = ofDensity (sourceTMSV n hn) := by
  rw [isometryPush_rankOne]
  simp only [LinearIsometryEquiv.coe_toLinearIsometry, two_mode_squeezing_vacuum]
  rfl

end Inflation.Bosonic

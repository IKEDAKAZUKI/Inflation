import Inflation.Bosonic.MixedPreparedGram

/-! Noncentered second-moment transport for the original reduced mixed output. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open InnerProductSpace FockTraceClass

/-- K=diag(A,I_R) in the original SR ordering. -/
def reducedInputMatrix (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ)
    (i j : TwoModeQuadratureIndex) : ℝ := preparedMomentCoefficients S i (Sum.inl j)

/-- B acts on S and zero on the external reference. -/
def reducedEnvironmentMatrix (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ)
    (i : TwoModeQuadratureIndex) (a : Fin 2) : ℝ := preparedMomentCoefficients S i (Sum.inr a)

def mixedReducedMean (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ)
    (d : TwoModeQuadratureIndex → ℝ) (dE : Fin 2 → ℝ) (i : TwoModeQuadratureIndex) : ℝ :=
  (∑ j,reducedInputMatrix S i j*d j) + ∑ a,reducedEnvironmentMatrix S i a*dE a

def mixedReducedCovariance (S V : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ)
    (VE : Fin 2 → Fin 2 → ℝ) (i j : TwoModeQuadratureIndex) : ℝ :=
  transportedFockCovariance (reducedInputMatrix S) V i j +
    ∑ a,∑ b,reducedEnvironmentMatrix S i a*VE a b*reducedEnvironmentMatrix S j b

lemma mixed_reduced_mean_evaluated
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (rho : FockDensity (ℕ × ℕ)) (hrho : HasFiniteFockEnergy rho.operator)
    (sigma : FockDensity ℕ) (hsigma : HasFiniteOneModeEnergy sigma.operator)
    (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ) :
    purificationMean (mixedOutputFactor U rho sigma) (mixedOutputQuadratures U rho hrho sigma hsigma S) =
      mixedReducedMean S (densityQuadratureMean rho hrho) (oneModeMean sigma hsigma) := by
  funext i
  rw [mixed_purification_mean]
  simp only [Fintype.sum_sum_type,mixedBasisMean,mixedReducedMean,reducedInputMatrix,reducedEnvironmentMatrix]

lemma mixed_reduced_covariance_evaluated
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (rho : FockDensity (ℕ × ℕ)) (hrho : HasFiniteFockEnergy rho.operator)
    (sigma : FockDensity ℕ) (hsigma : HasFiniteOneModeEnergy sigma.operator)
    (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ) :
    purificationCovariance (mixedOutputFactor U rho sigma) (mixedOutputQuadratures U rho hrho sigma hsigma S) =
      mixedReducedCovariance S (finiteEnergyCovariance rho hrho) (oneModeCovariance sigma hsigma) := by
  funext i j
  rw [mixed_purification_covariance]
  simp only [Fintype.sum_sum_type,mixedBasisCovariance,mul_zero,zero_mul,Finset.sum_const_zero,
    add_zero,zero_add,mixedReducedCovariance,transportedFockCovariance,reducedInputMatrix,reducedEnvironmentMatrix]

/-- Finite output energy, complete noncentered means and covariance are derived. -/
theorem mixed_prepared_covariance_from_graph
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ)
    (hU : ∀ (y : FockSpace (ℕ × ℕ)) (Y : TwoModeQuadratureIndex → FockSpace (ℕ × ℕ)),
      (∀ i, HasQuadratureImage i y (Y i)) → ∀ i,
      HasQuadratureImage i (U y) (U (∑ k, (S i k : ℂ) • Y k)))
    (rho : FockDensity (ℕ × ℕ)) (hrho : HasFiniteFockEnergy rho.operator)
    (sigma : FockDensity ℕ) (hsigma : HasFiniteOneModeEnergy sigma.operator) :
    HasFiniteFockEnergy (mixedPreparedDensity U rho sigma).operator ∧
      HasFockCovariance (mixedPreparedDensity U rho sigma).operator
        (mixedReducedMean S (densityQuadratureMean rho hrho) (oneModeMean sigma hsigma))
        (mixedReducedCovariance S (finiteEnergyCovariance rho hrho) (oneModeCovariance sigma hsigma)) := by
  have h := mixed_prepared_finite_energy_and_gram U S hU rho hrho sigma hsigma
  rw [mixed_reduced_mean_evaluated,mixed_reduced_covariance_evaluated] at h
  exact h

/-- Same original prepared channel, with output moments obtained from a bounded Weyl law. -/
theorem mixed_prepared_covariance_from_weyl
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ)
    (hW : ∀ (a : JointQuadratureDirection) (x : FockSpace (ℕ × ℕ)),
      jointWeyl a (U x) = U (jointWeyl (jointWeylPullback S a) x))
    (rho : FockDensity (ℕ × ℕ)) (hrho : HasFiniteFockEnergy rho.operator)
    (sigma : FockDensity ℕ) (hsigma : HasFiniteOneModeEnergy sigma.operator) :
    HasFiniteFockEnergy
        (((densityPreparedChannel U sigma).tensor ℕ (ofDensity rho)).val) ∧
      HasFockCovariance
        (((densityPreparedChannel U sigma).tensor ℕ (ofDensity rho)).val)
        (mixedReducedMean S (densityQuadratureMean rho hrho) (oneModeMean sigma hsigma))
        (mixedReducedCovariance S (finiteEnergyCovariance rho hrho) (oneModeCovariance sigma hsigma)) := by
  apply mixed_prepared_covariance_from_graph U S _ rho hrho sigma hsigma
  intro x X hX i
  have h := unitary_graph_action_of_weyl_intertwining U S (fun _ => 0)
    (by simpa only [mul_zero,Finset.sum_const_zero,Complex.ofReal_zero,mul_zero,
      Complex.exp_zero,one_smul] using hW) x X hX i
  simpa only [Complex.ofReal_zero,zero_smul,add_zero] using h

end Inflation.Bosonic

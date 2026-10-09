import Mukanov.Bosonic.AmplifierOutput
import Mukanov.Bosonic.PreparedSourceBridge
import Mukanov.Bosonic.PreparedPurificationNormalization
import Mukanov.Bosonic.QSICanonicalCore

/-! Independent source-facing contracts for external review v27.
The amplifier contracts receive only its original physical parameter range
and positive input energy. General dilation contracts retain an actual U and
its bounded Weyl law. Original MS/QSI implementing dynamics remain separate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Mukanov.PaperSpecV36
open Mukanov.Bosonic InnerProductSpace
open Mukanov.Bosonic.FockTraceClass
open scoped ComplexOrder

/-- Explicit environment columns and the unchanged arbitrary reference output. -/
def OriginalAllReferencePurification : Prop :=
  ∀ (ι ε κ : Type) (U : FockSpace (ι × ε) ≃ₗᵢ[ℂ] FockSpace (ι × ε))
    (sigma : FockTraceClass ε) (hsigma : IsDensity sigma) (x : FockSpace (ι × κ)),
    HasSum (fun p : ε × ε =>
      ‖fockSlice p.2 (preparedJointVector U x (CFC.sqrt sigma.val (ket p.1)))‖^2) (‖x‖^2) ∧
    ∃ T : FockSpace (ε × ε) →L[ℂ] FockSpace (ι × κ),
      IsFockHilbertSchmidt T ∧
      ((preparedDilation U sigma hsigma).tensor κ (rankOneOp x x)).val = T.comp T.adjoint ∧
      ∀ p : ε × ε, T (ket p) =
        fockSlice p.2 (preparedJointVector U x (CFC.sqrt sigma.val (ket p.1)))

theorem originalAllReferencePurification_checked : OriginalAllReferencePurification := by
  intro ι ε κ U sigma hsigma x
  refine ⟨prepared_kraus_column_square_sum U sigma hsigma x,
    preparedPurification U sigma hsigma x, prepared_purification_hs U sigma hsigma x,
    prepared_purification_factorization U sigma hsigma x, ?_⟩
  intro p
  exact fock_column_operator_ket _ _ p

/-- Same reduced source output and the manuscript's original X,Y matrix formula. -/
def OriginalPreparedSourceMoments : Prop :=
  ∀ (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (S : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℝ),
    (∀ (a : JointQuadratureDirection) (x : FockSpace (ℕ × ℕ)),
      jointWeyl a (U x) = U (jointWeyl (jointWeylPullback S a) x)) →
    ∀ (sigma : FockDensity ℕ) (hsigma : HasFiniteOneModeEnergy sigma.operator)
      (n : ℝ) (hn : 0 < n),
    let C := preparedDilation U (ofDensity sigma) ⟨sigma.positive,sigma.trace_one⟩
    HasFiniteFockEnergy (C.sourceTMSVOutput n hn).val ∧
      HasFockCovariance (C.sourceTMSVOutput n hn).val
        (fun i => if i.1 = 0 then ∑ k, S i (1,k) * oneModeMean sigma hsigma k else 0)
        (tmsvOutputCovariance (preparedMomentData S sigma hsigma) n)

theorem originalPreparedSourceMoments_checked : OriginalPreparedSourceMoments := by
  intro U S hW sigma hsigma n hn
  exact prepared_source_original_moments U S hW sigma hsigma n hn

/-- Retain the actual reference marginal, including its derived moment domain. -/
def OriginalRetainedReferenceOutput : Prop :=
  ∀ (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (S : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℝ),
    (∀ (a : JointQuadratureDirection) (x : FockSpace (ℕ × ℕ)),
      jointWeyl a (U x) = U (jointWeyl (jointWeylPullback S a) x)) →
    ∀ (reference : FockDensity (ℕ × ℕ)), HasFiniteFockEnergy reference.operator →
    ∀ (n : ℝ) (hn : 0 < n),
    let sigma := retainedEnvironmentDensity reference
    let C := retainedDilation U (ofDensity reference) ⟨reference.positive,reference.trace_one⟩
    ∃ hsigma : HasFiniteOneModeEnergy sigma.operator,
      HasFiniteFockEnergy (C.sourceTMSVOutput n hn).val ∧
      HasFockCovariance (C.sourceTMSVOutput n hn).val
        (fun i => if i.1 = 0 then ∑ k, S i (1,k) * oneModeMean sigma hsigma k else 0)
        (tmsvOutputCovariance (preparedMomentData S sigma hsigma) n)

theorem originalRetainedReferenceOutput_checked : OriginalRetainedReferenceOutput := by
  intro U S hW reference he n hn
  exact ⟨retained_environment_finite_energy reference he,
    retained_source_original_moments U S hW reference he n hn⟩

/-- Physical parameters alone produce all sixteen entries of the SAME amplifier output. -/
def OriginalAmplifierOutputMoments : Prop :=
  ∀ (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) (n : ℝ) (hn : 0 < n),
    let g : ℝ := 1 / (1-lam^2)
    let C := vacuumAmplifier lam h0 h1
    HasFiniteFockEnergy (C.sourceTMSVOutput n hn).val ∧
      HasFockCovariance (C.sourceTMSVOutput n hn).val (fun _ => 0)
        (fun i j =>
          if i.1 = j.1 then
            if i.2 = j.2 then (if i.1=0 then g*(n+1)-1/2 else n+1/2) else 0
          else if i.2=j.2 then
            (1 / Real.sqrt (1-lam^2)) * Real.sqrt (n*(n+1)) * (if i.2=0 then 1 else -1)
          else 0)

theorem originalAmplifierOutputMoments_checked : OriginalAmplifierOutputMoments := by
  intro lam h0 h1 n hn
  have h := vacuum_amplifier_source_moments lam h0 h1 n hn
  have hv : tmsvOutputCovariance (amplifierGaussianData lam) n =
      (fun (i j : Fin 2 × Fin 2) =>
          if i.1 = j.1 then
            if i.2 = j.2 then (if i.1=0 then (1/(1-lam^2))*(n+1)-1/2 else n+1/2) else 0
          else if i.2=j.2 then
            (1 / Real.sqrt (1-lam^2)) * Real.sqrt (n*(n+1)) * (if i.2=0 then 1 else -1)
          else 0) := by
    rw [amplifier_covariance_entries lam h0 h1 n]
    funext i j
    simp only [amplifierSourceCovariance, amplifierGain, squeezingScale, one_div]
  exact ⟨h.1, hv ▸ h.2⟩

/-- The energy sum has its original positive number-basis terms and offset. -/
def OriginalAmplifierExactEnergy : Prop :=
  ∀ (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) (n : ℝ) (hn : 0 < n),
    HasSum (fun p : ℕ × ℕ => ((p.1 : ℝ)+(p.2 : ℝ)+1) *
      fockDiagonal ((vacuumAmplifier lam h0 h1).sourceTMSVOutput n hn).val p)
      (((1 / (1-lam^2)) + 1) * n + (1 / (1-lam^2)))

theorem originalAmplifierExactEnergy_checked : OriginalAmplifierExactEnergy := by
  intro lam h0 h1 n hn
  exact vacuum_amplifier_source_energy lam h0 h1 n hn

/-- Actual PT and logarithmic trace norm, with no covariance or implementer input. -/
def OriginalAmplifierEntanglement : Prop :=
  ∀ (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) (n : ℝ) (hn : 0 < n),
    (¬ 0 ≤ ((vacuumAmplifier lam h0 h1).sourceTMSVOutputPT n hn).val) ∧
    0 < Real.log ‖(vacuumAmplifier lam h0 h1).sourceTMSVOutputPT n hn‖ ∧
    ¬ (vacuumAmplifier lam h0 h1).IsEntanglementBreaking

theorem originalAmplifierEntanglement_checked : OriginalAmplifierEntanglement := by
  intro lam h0 h1 n hn
  exact ⟨vacuum_amplifier_source_npt lam h0 h1 n hn,
    vacuum_amplifier_source_log_positive lam h0 h1 n hn, vacuum_amplifier_not_eb lam h0 h1⟩

/-- The old root-free witness is applied after constructing its output premises. -/
def OriginalPreparedWitness : Prop :=
  ∀ (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (S : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℝ),
    (∀ (a : JointQuadratureDirection) (x : FockSpace (ℕ × ℕ)),
      jointWeyl a (U x) = U (jointWeyl (jointWeylPullback S a) x)) →
    ∀ (sigma : FockDensity ℕ) (hsigma : HasFiniteOneModeEnergy sigma.operator)
      (n : ℝ) (hn : 0 < n),
    0 < gaussianWitness (preparedMomentData S sigma hsigma) →
    ¬ 0 ≤ ((preparedDilation U (ofDensity sigma) ⟨sigma.positive,sigma.trace_one⟩).sourceTMSVOutputPT n hn).val

theorem originalPreparedWitness_checked : OriginalPreparedWitness := by
  intro U S hW sigma hsigma n hn hw
  exact prepared_source_npt_of_witness U S hW sigma hsigma n hn hw


/-- The core is an actual channel constructed from parameters, not a supplied map. -/
def OriginalCanonicalAllInputLaw : Prop :=
  ∀ (tau y : ℝ) (ht : 0 ≤ tau) (hcp : |1-tau| / 2 ≤ y)
    (T : FockTraceClass ℕ) (xi : WeylSpace),
    fockTrace (((canonicalLossAmplifier tau y ht hcp).map T).val * weyl xi) =
      Complex.exp ((-y * ‖xi‖^2 / 2 : ℝ) : ℂ) *
        fockTrace (T.val * weyl (Real.sqrt tau • xi))

theorem originalCanonicalAllInputLaw_checked : OriginalCanonicalAllInputLaw := by
  intro tau y ht hcp T xi
  exact canonical_loss_amplifier_weyl tau y ht hcp T xi

/-- The composition identity acts on arbitrary reference spaces and joint inputs. -/
def OriginalCanonicalReferenceComposition : Prop :=
  ∀ (t1 y1 t2 y2 : ℝ) (h1 : 0 ≤ t1) (h2 : 0 ≤ t2)
    (hc1 : |1-t1| / 2 ≤ y1) (hc2 : |1-t2| / 2 ≤ y2)
    (kappa : Type) (T : FockTraceClass (ℕ × kappa)),
    (canonicalLossAmplifier t2 y2 h2 hc2).tensor kappa
      ((canonicalLossAmplifier t1 y1 h1 hc1).tensor kappa T) =
      (canonicalLossAmplifier (t2*t1) (y2+t2*y1) (mul_nonneg h2 h1)
        (canonical_cp_composition t1 y1 t2 y2 h2 hc1 hc2)).tensor kappa T

theorem originalCanonicalReferenceComposition_checked : OriginalCanonicalReferenceComposition := by
  intro t1 y1 t2 y2 h1 h2 hc1 hc2 kappa T
  exact canonical_loss_amplifier_reference_composition t1 y1 t2 y2 h1 h2 hc1 hc2 kappa T

/-- Original QSI microscopic input constructs its canonical core's unrestricted law.
The anisotropic QSI channel is deliberately not identified with this core. -/
def OriginalQSICanonicalCoreLaw : Prop :=
  ∀ (mu N : ℝ) (D : Mat2) (hD : D.IsSymm) (hN : 0 ≤ N)
    (hCP : (qsiInfinitesimalCP D).PosSemidef) (T : FockTraceClass ℕ) (xi : WeylSpace),
    fockTrace (((qsiCanonicalCore mu N D hD hN hCP).map T).val * weyl xi) =
      Complex.exp ((-Real.sqrt (Matrix.det (qsiNoise mu N D)) * ‖xi‖^2 / 2 : ℝ) : ℂ) *
        fockTrace (T.val * weyl (Real.sqrt (Real.exp (-3*N)) • xi))

theorem originalQSICanonicalCoreLaw_checked : OriginalQSICanonicalCoreLaw := by
  intro mu N D hD hN hCP T xi
  exact qsi_canonical_core_weyl mu N D hD hN hCP T xi

/-- The canonical QSI core includes zero time without dividing by zero noise. -/
def OriginalQSICanonicalZero : Prop :=
  ∀ (mu : ℝ) (D : Mat2) (hD : D.IsSymm) (hCP : (qsiInfinitesimalCP D).PosSemidef),
    qsiCanonicalCore mu 0 D hD (by norm_num) hCP = FockChannel.identity ℕ

theorem originalQSICanonicalZero_checked : OriginalQSICanonicalZero := by
  intro mu D hD hCP
  exact qsi_canonical_core_zero mu D hD hCP

/-- L,R are constructed from the ORIGINAL matrix functions, never supplied as inputs. -/
def OriginalQSICanonicalMatrices : Prop :=
  ∀ (mu N : ℝ) (D : Mat2) (hD : D.IsSymm) (hN : 0 < N)
    (hCP : (qsiInfinitesimalCP D).PosSemidef),
    let X := qsiXMatrix mu N
    let Y := qsiNoise mu N D
    let L := positiveNoiseLeft Y
    let R := positiveResponseRight X Y
    Y.PosDef ∧ L.PosDef ∧ Matrix.det L = 1 ∧ Matrix.det R = 1 ∧
      L * Mat2.omega * L.transpose = Mat2.omega ∧
      R * Mat2.omega * R.transpose = Mat2.omega ∧
      L * (Real.sqrt (Real.exp (-3*N)) • (1 : Mat2)) * R = X ∧
      L * (Real.sqrt (Matrix.det Y) • (1 : Mat2)) * L.transpose = Y

theorem originalQSICanonicalMatrices_checked : OriginalQSICanonicalMatrices := by
  intro mu N D hD hN hCP
  exact qsi_positive_canonicalization mu N D hD hN hCP

end Mukanov.PaperSpecV36

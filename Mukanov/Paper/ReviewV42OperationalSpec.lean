import Mukanov.Bosonic.AllRankBoundaryRegression

/-! Independent original-output specifications for external review v31.
Every main mixed/source result retains original C, X,Y and input state. The
output domain is derived, and the qualitative covariance geometry is separated
from a still-unproved quantitative Williamson identification. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
namespace Mukanov.PaperSpecV42Operational
open Mukanov.Bosonic Mukanov.Bosonic.FockTraceClass

def OriginalAllRankMixedMomentLaw : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1),
    ActualGaussianWeylLaw C Phi.X Phi.Y → Phi.Physical →
    ∀ (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator),
      HasFiniteFockEnergy (channelOutputDensity C rho).operator ∧
      HasFockCovariance (channelOutputDensity C rho).operator
        (channelMomentMean Phi.X (densityQuadratureMean rho he))
        (channelMomentCovariance Phi.X Phi.Y (finiteEnergyCovariance rho he))

theorem originalAllRankMixedMomentLaw_checked : OriginalAllRankMixedMomentLaw := actual_gaussian_all_rank_moment_law

def OriginalAllRankIntrinsicMoments : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1),
    ActualGaussianWeylLaw C Phi.X Phi.Y → Phi.Physical →
    ∀ (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator),
      ∃ ho : HasFiniteFockEnergy (channelOutputDensity C rho).operator,
        densityQuadratureMean (channelOutputDensity C rho) ho = channelMomentMean Phi.X (densityQuadratureMean rho he) ∧
        finiteEnergyCovariance (channelOutputDensity C rho) ho =
          channelMomentCovariance Phi.X Phi.Y (finiteEnergyCovariance rho he)

theorem originalAllRankIntrinsicMoments_checked : OriginalAllRankIntrinsicMoments := actual_gaussian_mixed_intrinsic_moments

def OriginalAllRankWholeRootGraph : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1),
    ActualGaussianWeylLaw C Phi.X Phi.Y → Phi.Physical →
    ∀ (rho : FockDensity (ℕ × ℕ)), HasFiniteFockEnergy rho.operator →
      ∃ ho : HasFiniteFockEnergy (channelOutputDensity C rho).operator,
        (∀ i : TwoModeQuadratureIndex, IsFockHilbertSchmidt
          (quadratureOnSqrt (channelOutputDensity C rho).operator (channelOutputDensity C rho).positive ho i)) ∧
        ∀ (i : TwoModeQuadratureIndex) (x : FockSpace (ℕ × ℕ)),
          HasQuadratureImage i (CFC.sqrt (channelOutputDensity C rho).operator x)
            (quadratureOnSqrt (channelOutputDensity C rho).operator (channelOutputDensity C rho).positive ho i x)

theorem originalAllRankWholeRootGraph_checked : OriginalAllRankWholeRootGraph := actual_gaussian_output_whole_root_domain

def OriginalAllRankMixedSpectralEnergy : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1),
    ActualGaussianWeylLaw C Phi.X Phi.Y → Phi.Physical →
    ∀ (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator),
      HasSum (fun p => fockEnergyWeight p*fockDiagonal (channelOutputDensity C rho).operator p)
        ((∑ i : TwoModeQuadratureIndex,
          (channelMomentCovariance Phi.X Phi.Y (finiteEnergyCovariance rho he) i i +
            (channelMomentMean Phi.X (densityQuadratureMean rho he) i)^2))/2)

theorem originalAllRankMixedSpectralEnergy_checked : OriginalAllRankMixedSpectralEnergy := actual_gaussian_mixed_spectral_energy

def OriginalAllRankSourceMoments : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1),
    ActualGaussianWeylLaw C Phi.X Phi.Y → Phi.Physical → ∀ (n : ℝ) (hn : 0 < n),
      HasFiniteFockEnergy (C.sourceTMSVOutput n hn).val ∧
      HasFockCovariance (C.sourceTMSVOutput n hn).val 0 (tmsvOutputCovariance Phi.toOneModeGaussianData n)

theorem originalAllRankSourceMoments_checked : OriginalAllRankSourceMoments := actual_gaussian_all_rank_source_moments

def OriginalAllRankSourceSpectralEnergy : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1),
    ActualGaussianWeylLaw C Phi.X Phi.Y → Phi.Physical → ∀ (n : ℝ) (hn : 0 < n),
      HasSum (fun p : ℕ × ℕ => ((p.1:ℝ)+(p.2:ℝ)+1)*fockDiagonal (C.sourceTMSVOutput n hn).val p)
        ((∑ i : TwoModeQuadratureIndex, tmsvOutputCovariance Phi.toOneModeGaussianData n i i)/2)

theorem originalAllRankSourceSpectralEnergy_checked : OriginalAllRankSourceSpectralEnergy := actual_gaussian_all_rank_source_energy

def OriginalGeneralHamiltonianOutputMoments : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1),
    ActualGaussianWeylLaw C Phi.X Phi.Y → Phi.Physical →
    ∀ (h : Mat2) (hh : h.PosDef) (n : ℝ) (hn : 0 < n),
      HasFiniteFockEnergy (C.tensor ℕ (ofDensity (hamiltonianPreparedSource h hh n hn))).val ∧
      HasFockCovariance (C.tensor ℕ (ofDensity (hamiltonianPreparedSource h hh n hn))).val 0
        (tmsvOutputCovariance (hamiltonianInputGaussianData Phi h).toOneModeGaussianData n)

theorem originalGeneralHamiltonianOutputMoments_checked : OriginalGeneralHamiltonianOutputMoments :=
  actual_hamiltonian_prepared_output_moments

def OriginalGeneralHamiltonianOutputEnergy : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1),
    ActualGaussianWeylLaw C Phi.X Phi.Y → Phi.Physical →
    ∀ (h : Mat2) (hh : h.PosDef) (n : ℝ) (hn : 0 < n),
      HasSum (fun p : ℕ × ℕ => ((p.1:ℝ)+(p.2:ℝ)+1)*
        fockDiagonal (C.tensor ℕ (ofDensity (hamiltonianPreparedSource h hh n hn))).val p)
        ((∑ i : TwoModeQuadratureIndex,
          tmsvOutputCovariance (hamiltonianInputGaussianData Phi h).toOneModeGaussianData n i i)/2)

theorem originalGeneralHamiltonianOutputEnergy_checked : OriginalGeneralHamiltonianOutputEnergy :=
  actual_hamiltonian_prepared_output_energy

def OriginalDirectPTThreshold : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1),
    ActualGaussianWeylLaw C Phi.X Phi.Y → Phi.Physical → ∀ (n : ℝ) (hn : 0 < n),
      0 ≤ (C.sourceTMSVOutputPT n hn).val → Phi.toOneModeGaussianData.GaussianEBScalar

theorem originalDirectPTThreshold_checked : OriginalDirectPTThreshold := actual_gaussian_direct_pt_threshold

def OriginalPhysicalCovarianceAndRealReversal : Prop :=
  ∀ (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator),
    Matrix.PosDef (finiteEnergyCovariance rho he) ∧
      (referencePTCovariance (finiteEnergyCovariance rho he)).PosDef

theorem originalPhysicalCovarianceAndRealReversal_checked : OriginalPhysicalCovarianceAndRealReversal :=
  actual_covariance_and_reversal_posDef

def OriginalAllRankSourceRealPositive : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1),
    ActualGaussianWeylLaw C Phi.X Phi.Y → Phi.Physical → ∀ (n : ℝ) (hn : 0 < n),
      (tmsvOutputCovariance Phi.toOneModeGaussianData n).PosDef ∧
      (referencePTCovariance (tmsvOutputCovariance Phi.toOneModeGaussianData n)).PosDef

theorem originalAllRankSourceRealPositive_checked : OriginalAllRankSourceRealPositive :=
  actual_gaussian_source_covariance_positive

def OriginalHamiltonianSourceRealPositive : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1),
    ActualGaussianWeylLaw C Phi.X Phi.Y → Phi.Physical →
    ∀ (h : Mat2) (hh : h.PosDef) (n : ℝ) (hn : 0 < n),
      (tmsvOutputCovariance (hamiltonianInputGaussianData Phi h).toOneModeGaussianData n).PosDef ∧
      (referencePTCovariance (tmsvOutputCovariance (hamiltonianInputGaussianData Phi h).toOneModeGaussianData n)).PosDef

theorem originalHamiltonianSourceRealPositive_checked : OriginalHamiltonianSourceRealPositive :=
  actual_hamiltonian_source_covariance_positive

def OriginalSameSourcePhysicalGeometry : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1),
    ActualGaussianWeylLaw C Phi.X Phi.Y → Phi.Physical → ∀ (n : ℝ) (hn : 0 < n),
      HasFiniteFockEnergy (C.sourceTMSVOutput n hn).val ∧
      HasFockCovariance (C.sourceTMSVOutput n hn).val 0 (tmsvOutputCovariance Phi.toOneModeGaussianData n) ∧
      (fockUncertaintyMatrix (tmsvOutputCovariance Phi.toOneModeGaussianData n)).PosSemidef ∧
      (referencePTCovariance (tmsvOutputCovariance Phi.toOneModeGaussianData n)).PosDef

theorem originalSameSourcePhysicalGeometry_checked : OriginalSameSourcePhysicalGeometry :=
  actual_gaussian_source_physical_geometry

def OriginalNonlocalCrossShearImplementer : Prop :=
  ∀ r : ℝ, ∃ U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ),
    ∀ (a : JointQuadratureDirection) (x : FockSpace (ℕ × ℕ)),
      jointWeyl a (U x)=U (jointWeyl (jointWeylPullback (crossShearMatrix r) a) x)

theorem originalNonlocalCrossShearImplementer_checked : OriginalNonlocalCrossShearImplementer :=
  fun r => ⟨crossShearUnitary r,cross_shear_implements r⟩

def OriginalConstructedSingularNoiseChannel : Prop :=
  ∀ (r : ℝ), r ≠ 0 →
    ActualGaussianWeylLaw (singularNoiseChannel r) 1 (singularMomentumNoise r) ∧
      Matrix.det (singularMomentumNoise r)=0 ∧ singularMomentumNoise r ≠ 0 ∧
      (singularNoiseGaussianData r).Physical

theorem originalConstructedSingularNoiseChannel_checked : OriginalConstructedSingularNoiseChannel := by
  intro r hr
  exact ⟨singular_noise_channel_weyl r,singular_momentum_noise_det r,
    singular_momentum_noise_nonzero r hr,singular_noise_gaussian_physical r⟩

def OriginalSingularNoiseSameVacuumDilation : Prop :=
  ∀ (r : ℝ) (T : FockTraceClass ℕ),
    (singularNoiseChannel r).map T =
      partialTrace (isometryPush (crossShearUnitary r).toLinearIsometry (densityInsertion numberVacuum T))

theorem originalSingularNoiseSameVacuumDilation_checked : OriginalSingularNoiseSameVacuumDilation := by
  intro r T
  rfl

def OriginalConstructedBoundaryMixedMoments : Prop :=
    HasJointMomentLaw (FockChannel.identity ℕ) 1 0 ∧
    HasJointMomentLaw sharpBoundaryChannel (columnResponse sharpBoundaryVector) ((1/2 : ℝ) • (1 : Mat2)) ∧
    HasJointMomentLaw (singularNoiseChannel 1) 1 (singularMomentumNoise 1) ∧
    HasJointMomentLaw vacuumResetBoundaryChannel 0 ((1/2 : ℝ) • (1 : Mat2)) ∧
    HasJointMomentLaw conjugatingBoundaryChannel conjugatingBoundaryResponse 1

theorem originalConstructedBoundaryMixedMoments_checked : OriginalConstructedBoundaryMixedMoments :=
  actual_all_rank_boundary_moment_regression

def OriginalNonzeroSingularNoiseNPTRegression : Prop :=
  ∀ (n : ℝ) (hn : 0 < n),
    Matrix.det (singularMomentumNoise 1)=0 ∧ singularMomentumNoise 1 ≠ 0 ∧
    HasFiniteFockEnergy ((singularNoiseChannel 1).sourceTMSVOutput n hn).val ∧
    HasFockCovariance ((singularNoiseChannel 1).sourceTMSVOutput n hn).val 0
      (tmsvOutputCovariance (singularNoiseGaussianData 1).toOneModeGaussianData n) ∧
    (referencePTCovariance (tmsvOutputCovariance (singularNoiseGaussianData 1).toOneModeGaussianData n)).PosDef ∧
    ¬ 0 ≤ ((singularNoiseChannel 1).sourceTMSVOutputPT n hn).val

theorem originalNonzeroSingularNoiseNPTRegression_checked : OriginalNonzeroSingularNoiseNPTRegression :=
  actual_nonzero_singular_noise_source_regression

end Mukanov.PaperSpecV42Operational

import Mukanov.Bosonic.SignedGaussianPairCharacteristic
import Mukanov.Bosonic.PartialTransposeCharacteristic
import Mukanov.Bosonic.WeylMomentTransport

/-! Independent original-source specifications for bounded Weyl recovery,
signed Gaussian characteristic functions, and the actual partial transpose.
The original infinite spectral operators and separate trace-class domains are
retained in the propositions, before their proofs invoke implementation lemmas. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
namespace Mukanov.PaperSpecV42
open Mukanov.Bosonic Mukanov.Bosonic.FockTraceClass Filter Topology

def OriginalSignedGaussianWeyl : Prop :=
  ∀ (nu : ℝ), 0 < nu → ∀ xi : WeylSpace,
    fockTrace (signedGaussianOperator nu * weyl xi) = Complex.exp ((-nu*‖xi‖^2/2 : ℝ):ℂ)

theorem originalSignedGaussianWeyl_checked : OriginalSignedGaussianWeyl := signed_gaussian_weyl_characteristic

def OriginalSignedSubvacuum : Prop :=
  ∀ (nu : ℝ), 0 < nu → nu < 1/2 →
    fockTrace (signedGaussianOperator nu)=1 ∧ ¬ 0 ≤ signedGaussianOperator nu ∧
      fockTraceNorm (signedGaussianOperator nu)=1/(2*nu) ∧
      ∀ xi : WeylSpace, fockTrace (signedGaussianOperator nu*weyl xi)=
        Complex.exp ((-nu*‖xi‖^2/2 : ℝ):ℂ)

theorem originalSignedSubvacuum_checked : OriginalSignedSubvacuum := signed_gaussian_subvacuum_regression

def OriginalSignedCharacteristicUniqueness : Prop :=
  ∀ (nu : ℝ), 0 < nu → ∀ T : FockTraceClass ℕ,
    (∀ xi : WeylSpace, fockTrace (T.val*weyl xi)=Complex.exp ((-nu*‖xi‖^2/2 : ℝ):ℂ)) →
      T.val=signedGaussianOperator nu

theorem originalSignedCharacteristicUniqueness_checked : OriginalSignedCharacteristicUniqueness :=
  signed_gaussian_characteristic_unique

def OriginalSignedPairTensor : Prop :=
  ∀ (nu mu : ℝ), 0 < nu → 0 < mu →
    signedGaussianPair nu mu=fockTensorOperator (signedGaussianOperator nu) (signedGaussianOperator mu)

theorem originalSignedPairTensor_checked : OriginalSignedPairTensor := signed_gaussian_pair_tensor

def OriginalSignedPairWeyl : Prop :=
  ∀ (nu mu : ℝ), 0 < nu → 0 < mu → ∀ xi zeta : WeylSpace,
    fockTrace (signedGaussianPair nu mu*fockTensorOperator (weyl xi) (weyl zeta)) =
      Complex.exp ((-nu*‖xi‖^2/2-mu*‖zeta‖^2/2 : ℝ):ℂ)

theorem originalSignedPairWeyl_checked : OriginalSignedPairWeyl := signed_gaussian_pair_weyl_characteristic

def OriginalDiagonalSignedPairIdentification : Prop :=
  ∀ (nu mu : ℝ), 0 < nu → 0 < mu → ∀ T : FockTraceClass (ℕ × ℕ),
    (∀ xi zeta : WeylSpace, jointWeylCharacteristic T xi zeta =
      Complex.exp ((-nu*‖xi‖^2/2-mu*‖zeta‖^2/2 : ℝ):ℂ)) →
      T.val=signedGaussianPair nu mu ∧
        Real.log ‖T‖=max 0 (-Real.log (2*nu))+max 0 (-Real.log (2*mu))

theorem originalDiagonalSignedPairIdentification_checked : OriginalDiagonalSignedPairIdentification := by
  intro nu mu hn hm T hT
  exact ⟨signed_gaussian_pair_characteristic_unique nu mu hn hm T hT,
    signed_gaussian_pair_identified_log_norm nu mu hn hm T hT⟩

def OriginalFiniteCutoffTraceNorm : Prop :=
  ∀ T : FockTraceClass (ℕ × ℕ),
    Tendsto (fun s : Finset ℕ => fockFiniteCompression (s ×ˢ s) T) atTop (𝓝 T)

theorem originalFiniteCutoffTraceNorm_checked : OriginalFiniteCutoffTraceNorm := fock_square_compression_tendsto

def OriginalSeparatePTTracePairing : Prop :=
  ∀ (rho T : FockTraceClass (ℕ × ℕ)), HasReferencePartialTranspose rho.val T.val →
    ∀ A B : FockOperator ℕ,
      boundedPairing (fockTensorOperator A B) T =
        boundedPairing (fockTensorOperator A (fockTranspose B)) rho

theorem originalSeparatePTTracePairing_checked : OriginalSeparatePTTracePairing := reference_pt_tensor_pairing

def OriginalSeparatePTWeyl : Prop :=
  ∀ (rho T : FockTraceClass (ℕ × ℕ)), HasReferencePartialTranspose rho.val T.val →
    ∀ xi zeta : WeylSpace,
      jointWeylCharacteristic T xi zeta=jointWeylCharacteristic rho xi (referenceTransposeParameter zeta)

theorem originalSeparatePTWeyl_checked : OriginalSeparatePTWeyl := reference_pt_joint_weyl_characteristic

def OriginalSameChannelSourcePTCharacteristic : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (n : ℝ) (hn : 0 < n) (xi zeta : WeylSpace),
    jointWeylCharacteristic (C.sourceTMSVOutputPT n hn) xi zeta =
      jointWeylCharacteristic (C.sourceTMSVOutput n hn) xi (referenceTransposeParameter zeta)

theorem originalSameChannelSourcePTCharacteristic_checked : OriginalSameChannelSourcePTCharacteristic :=
  actual_source_output_pt_characteristic

def OriginalAllRankGaussianSourcePTCharacteristic : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (X Y : OnePhaseMatrix), ActualGaussianWeylLaw C X Y →
    ∀ (n : ℝ) (hn : 0 < n) (xi zeta : WeylSpace),
      jointWeylCharacteristic (C.sourceTMSVOutputPT n hn) xi zeta =
        Complex.exp ((-oneCovarianceForm Y xi/2 : ℝ):ℂ)*
          Complex.exp (tmsvDisplacementExponent (tmsvParameter n)
            (weylAmplitude (oneWeylPullback X xi)) (weylAmplitude (referenceTransposeParameter zeta)))

theorem originalAllRankGaussianSourcePTCharacteristic_checked : OriginalAllRankGaussianSourcePTCharacteristic :=
  actual_gaussian_source_pt_characteristic

def OriginalBoundedWeylRootSquare : Prop :=
  ∀ (rho : FockDensity (ℕ × ℕ)) (a : JointQuadratureDirection) (t : ℝ),
    fockHSSquare (densityWeylSlope rho a t)=2*(1-(densityWeylCharacteristic rho (t • a)).re)/t^2

theorem originalBoundedWeylRootSquare_checked : OriginalBoundedWeylRootSquare := density_weyl_slope_square

def OriginalWeylQuadraticDomainRecovery : Prop :=
  ∀ (rho : FockDensity (ℕ × ℕ)) (B : TwoModeQuadratureIndex → ℝ),
    (∀ i : TwoModeQuadratureIndex,
      Tendsto (fun t : ℝ => 2*(1-(densityWeylCharacteristic rho (t • quadratureDirection i)).re)/t^2)
        (𝓝[≠] 0) (𝓝 (B i))) → HasFiniteFockEnergy rho.operator

theorem originalWeylQuadraticDomainRecovery_checked : OriginalWeylQuadraticDomainRecovery :=
  finite_energy_of_weyl_quadratic_limits

def OriginalWeylRootGraphRecovery : Prop :=
  ∀ (rho : FockDensity (ℕ × ℕ)) (i : TwoModeQuadratureIndex),
    Summable (fun k : ℕ × ℕ => ‖CFC.sqrt rho.operator (quadratureProbe i k)‖^2) →
    ∀ x : FockSpace (ℕ × ℕ), ∃ y : FockSpace (ℕ × ℕ),
      HasQuadratureImage i (CFC.sqrt rho.operator x) y

theorem originalWeylRootGraphRecovery_checked : OriginalWeylRootGraphRecovery := by
  intro rho i hr x
  exact ⟨_,quadrature_root_row_graph rho i hr x⟩

def OriginalBoundedGaussianDomainTransport : Prop :=
  ∀ (rho sigma : FockDensity (ℕ × ℕ)), HasFiniteFockEnergy rho.operator →
    ∀ K N : JointPhaseMatrix,
      (∀ a : JointQuadratureDirection, densityWeylCharacteristic sigma a =
        Complex.exp ((-jointQuadraticForm N a/2 : ℝ):ℂ)*densityWeylCharacteristic rho (jointWeylPullback K a)) →
      HasFiniteFockEnergy sigma.operator

theorem originalBoundedGaussianDomainTransport_checked : OriginalBoundedGaussianDomainTransport :=
  transported_density_finite_energy

end Mukanov.PaperSpecV42

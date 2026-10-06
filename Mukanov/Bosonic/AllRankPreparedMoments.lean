import Mukanov.Bosonic.AllRankGaussianMoments
import Mukanov.Bosonic.HamiltonianGaussianOutput
import Mukanov.Bosonic.ChannelSourceWitness

/-! Return the all-rank domain construction to the original h_S-prepared
source, original raw channel, spectral energy and direct finite-source PT test. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open FockTraceClass
open scoped ComplexOrder

/-- Constructed output-domain witness and literal intrinsic mixed moments. -/
theorem actual_gaussian_mixed_intrinsic_moments (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical)
    (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator) :
    ∃ ho : HasFiniteFockEnergy (channelOutputDensity C rho).operator,
      densityQuadratureMean (channelOutputDensity C rho) ho =
        channelMomentMean Phi.X (densityQuadratureMean rho he) ∧
      finiteEnergyCovariance (channelOutputDensity C rho) ho =
        channelMomentCovariance Phi.X Phi.Y (finiteEnergyCovariance rho he) := by
  obtain ⟨ho,hV⟩ := actual_gaussian_all_rank_moment_law C Phi hC hCP rho he
  exact ⟨ho,mixed_fock_moments_unique (finite_energy_density_covariance _ ho) hV⟩

/-- The SAME output square root lands in each original coefficient graph
on every vector, with bounded Hilbert--Schmidt images constructed from that root. -/
theorem actual_gaussian_output_whole_root_domain (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical)
    (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator) :
    ∃ ho : HasFiniteFockEnergy (channelOutputDensity C rho).operator,
      (∀ i : TwoModeQuadratureIndex,
        IsFockHilbertSchmidt (quadratureOnSqrt (channelOutputDensity C rho).operator
          (channelOutputDensity C rho).positive ho i)) ∧
      ∀ (i : TwoModeQuadratureIndex) (x : FockSpace (ℕ × ℕ)),
        HasQuadratureImage i (CFC.sqrt (channelOutputDensity C rho).operator x)
          (quadratureOnSqrt (channelOutputDensity C rho).operator (channelOutputDensity C rho).positive ho i x) := by
  have ho := (actual_gaussian_all_rank_moment_law C Phi hC hCP rho he).1
  exact ⟨ho,quadrature_on_sqrt_hs _ _ ho,quadrature_on_sqrt_domain _ _ ho⟩

/-- The actually prepared channel retains every response/noise rank. -/
theorem actual_hamiltonian_input_all_rank_moment_law (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical) (h : Mat2) (hh : h.PosDef) :
    HasJointMomentLaw (hamiltonianInputChannel C h hh)
      (hamiltonianInputGaussianData Phi h).X (hamiltonianInputGaussianData Phi h).Y :=
  actual_gaussian_all_rank_moment_law _ _ (hamiltonian_input_gaussian_weyl C Phi hC h hh)
    (hamiltonian_input_gaussian_physical Phi hCP h hh)

/-- Same raw C acting on the actual h_S-prepared source density. -/
theorem actual_hamiltonian_prepared_output_moments (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical)
    (h : Mat2) (hh : h.PosDef) (n : ℝ) (hn : 0 < n) :
    HasFiniteFockEnergy (C.tensor ℕ (ofDensity (hamiltonianPreparedSource h hh n hn))).val ∧
      HasFockCovariance (C.tensor ℕ (ofDensity (hamiltonianPreparedSource h hh n hn))).val 0
        (tmsvOutputCovariance (hamiltonianInputGaussianData Phi h).toOneModeGaussianData n) := by
  rw [← hamiltonian_input_same_output C h hh n hn]
  exact channel_moment_law_source _ _ (actual_hamiltonian_input_all_rank_moment_law C Phi hC hCP h hh) n hn

/-- Spectral energy belongs to that same original prepared-input output. -/
theorem actual_hamiltonian_prepared_output_energy (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical)
    (h : Mat2) (hh : h.PosDef) (n : ℝ) (hn : 0 < n) :
    HasSum (fun p : ℕ × ℕ => ((p.1:ℝ)+(p.2:ℝ)+1)*
      fockDiagonal (C.tensor ℕ (ofDensity (hamiltonianPreparedSource h hh n hn))).val p)
      ((∑ i : TwoModeQuadratureIndex,
        tmsvOutputCovariance (hamiltonianInputGaussianData Phi h).toOneModeGaussianData n i i)/2) := by
  rw [← hamiltonian_input_same_output C h hh n hn]
  exact channel_source_spectral_energy _ _ (actual_hamiltonian_input_all_rank_moment_law C Phi hC hCP h hh) n hn

/-- Direct necessity now uses the moments of the ORIGINAL output.
No isotropic postprocessing or limit of unbounded output moments is required. -/
theorem actual_gaussian_direct_pt_threshold (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical)
    (n : ℝ) (hn : 0 < n) (hp : 0 ≤ (C.sourceTMSVOutputPT n hn).val) :
    Phi.toOneModeGaussianData.GaussianEBScalar :=
  channel_source_positive_pt_threshold C Phi hCP (actual_gaussian_all_rank_moment_law C Phi hC hCP) n hn hp

end Mukanov.Bosonic

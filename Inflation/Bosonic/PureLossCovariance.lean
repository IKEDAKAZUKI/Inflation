import Inflation.Bosonic.PureLossLadderMoments

/-! Exact first- and second-moment action of the constructed loss channel
for every finite-energy input, including non-Gaussian mixed inputs. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder

def lossQuadratureScale (eta : ℝ) (i : Fin 2 × Fin 2) : ℝ :=
  if i.1=0 then Real.sqrt eta else 1

def lossJointResponse (eta : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.diagonal (lossQuadratureScale eta)

def lossJointNoise (eta : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  fun i j=>if i=j ∧ i.1=0 then (1-eta)/2 else 0

def lossMean (eta : ℝ) (d : (Fin 2 × Fin 2) → ℝ) (i : Fin 2 × Fin 2) : ℝ :=
  lossQuadratureScale eta i*d i

def lossCovariance (eta : ℝ) (V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  fun i j=>lossQuadratureScale eta i*V i j*lossQuadratureScale eta j+lossJointNoise eta i j

lemma loss_covariance_matrix (eta : ℝ) (V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    lossCovariance eta V=lossJointResponse eta*V*(lossJointResponse eta).transpose+lossJointNoise eta := by
  ext i j
  simp [lossCovariance,lossJointResponse,Matrix.mul_apply,Matrix.diagonal_apply]

lemma pure_loss_density_finite_energy (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (eta : ℝ) (h0 : 0≤eta) (h1 : eta≤1) :
    HasFiniteFockEnergy (pureLossDensity eta h0 h1 rho).operator :=
  (FockTraceClass.pure_loss_energy_bound eta h0 h1 (FockTraceClass.ofDensity rho) rho.positive he).1

/-- The actual output first moments, not an assigned response matrix. -/
theorem pure_loss_mean_transform (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (eta : ℝ) (h0 : 0≤eta) (h1 : eta≤1)
    (hf : HasFiniteFockEnergy (pureLossDensity eta h0 h1 rho).operator) :
    densityQuadratureMean (pureLossDensity eta h0 h1 rho) hf=lossMean eta (densityQuadratureMean rho he) := by
  have hs := pure_loss_ann_system_moment rho he eta h0 h1 hf
  have hr := pure_loss_ann_reference_moment rho he eta h0 h1 hf
  funext i
  rcases i with ⟨s,b⟩
  change densityQuadratureMean (pureLossDensity eta h0 h1 rho) hf (s,b)=
    lossQuadratureScale eta (s,b)*densityQuadratureMean rho he (s,b)
  apply Complex.ofReal_injective
  push_cast
  rw [quadrature_mean_from_annihilation,quadrature_mean_from_annihilation]
  fin_cases s <;> fin_cases b <;>
    norm_num [lossQuadratureScale,hs,hr,Complex.star_def] <;> ring

/-- Vacuum noise is the weak-CCR contribution to the actual raw moments. -/
theorem pure_loss_raw_moment_transform (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (eta : ℝ) (h0 : 0≤eta) (h1 : eta≤1)
    (hf : HasFiniteFockEnergy (pureLossDensity eta h0 h1 rho).operator) (i j : Fin 2 × Fin 2) :
    rawRealMoment (pureLossDensity eta h0 h1 rho) hf i j=
      lossQuadratureScale eta i*rawRealMoment rho he i j*lossQuadratureScale eta j+lossJointNoise eta i j := by
  let out := pureLossDensity eta h0 h1 rho
  have hn0 := pure_loss_normal_system_moment rho he eta h0 h1 hf
  have hn1 := pure_loss_normal_reference_moment rho he eta h0 h1 hf
  have hm0 := pure_loss_anomalous_system_moment rho he eta h0 h1 hf
  have hm1 := pure_loss_anomalous_reference_moment rho he eta h0 h1 hf
  have hn01 := pure_loss_normal_cross_moment rho he eta h0 h1 hf
  have hm01 := pure_loss_anomalous_cross_moment rho he eta h0 h1 hf
  have hn10 := normal_moment_star out hf 0 1
  have hm10 := anomalous_moment_symmetric out hf 1 0
  have hnrev := normal_moment_star rho he 0 1
  have hmrev := anomalous_moment_symmetric rho he 1 0
  have hni0 := normal_moment_diagonal_im rho he 0
  have hni1 := normal_moment_diagonal_im rho he 1
  have hs : Real.sqrt eta^2=eta := Real.sq_sqrt h0
  have hc : (Real.sqrt eta:ℂ)^2=(eta:ℂ) := by exact_mod_cast hs
  rcases i with ⟨s,b⟩
  rcases j with ⟨t,d⟩
  unfold rawRealMoment
  rw [quadrature_raw_moment_chart,quadrature_raw_moment_chart]
  fin_cases s <;> fin_cases t <;> fin_cases b <;> fin_cases d <;>
    norm_num [lossQuadratureScale,lossJointNoise,hn10,hm10,out,hn0,hn1,hm0,hm1,hn01,hm01,
      hnrev,hmrev,Complex.star_def,hni0,hni1,hc,Complex.mul_re,Complex.mul_im] <;>
    ring_nf <;> simp only [hs] <;> ring

/-- Exact covariance of the same constructed noisy output for any finite-energy input. -/
theorem pure_loss_covariance_transform (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (eta : ℝ) (h0 : 0≤eta) (h1 : eta≤1)
    (hf : HasFiniteFockEnergy (pureLossDensity eta h0 h1 rho).operator) :
    finiteEnergyCovariance (pureLossDensity eta h0 h1 rho) hf=lossCovariance eta (finiteEnergyCovariance rho he) := by
  have hm := pure_loss_mean_transform rho he eta h0 h1 hf
  funext i j
  change finiteEnergyCovariance (pureLossDensity eta h0 h1 rho) hf i j=
    lossQuadratureScale eta i*finiteEnergyCovariance rho he i j*lossQuadratureScale eta j+
      lossJointNoise eta i j
  rw [finite_energy_covariance_raw,finite_energy_covariance_raw,
    pure_loss_raw_moment_transform rho he eta h0 h1 hf i j,congrFun hm i,congrFun hm j]
  simp only [lossMean]
  ring

/-- Transfer any intrinsic input covariance witness to the actual output.
The output moment domain is derived rather than included among the inputs. -/
theorem pure_loss_covariance_action (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (eta : ℝ) (h0 : 0≤eta) (h1 : eta≤1)
    {d : (Fin 2 × Fin 2) → ℝ} {V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ}
    (h : HasFockCovariance rho.operator d V) :
    HasFockCovariance (pureLossDensity eta h0 h1 rho).operator
      (lossMean eta d) (lossCovariance eta V) := by
  have hf := pure_loss_density_finite_energy rho he eta h0 h1
  have hm := pure_loss_mean_transform rho he eta h0 h1 hf
  have hv := pure_loss_covariance_transform rho he eta h0 h1 hf
  have hi := mixed_fock_moments_unique h (finite_energy_density_covariance rho he)
  rw [hi.1,hi.2,← hm,← hv]
  exact finite_energy_density_covariance (pureLossDensity eta h0 h1 rho) hf

end Inflation.Bosonic

import Inflation.Bosonic.PartialTransposeMoments

/-! Reference momentum reversal is derived for actual finite-energy mixed
moments. Positive bounded existing PT is enough: trace-class membership is
then derived, not imposed as an additional global PT-domain assumption. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder

def referenceMomentumSign (i : Fin 2 × Fin 2) : ℝ :=
  if i.1=1 ∧ i.2=1 then -1 else 1

def referenceMomentumFlip : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.diagonal referenceMomentumSign

def referencePTMean (d : (Fin 2 × Fin 2) → ℝ) (i : Fin 2 × Fin 2) : ℝ :=
  referenceMomentumSign i*d i

def referencePTCovariance (V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  fun i j=>referenceMomentumSign i*V i j*referenceMomentumSign j

lemma reference_pt_covariance_matrix (V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    referencePTCovariance V=referenceMomentumFlip*V*referenceMomentumFlip.transpose := by
  have hd : referenceMomentumFlip.transpose=referenceMomentumFlip := by
    simp [referenceMomentumFlip]
  rw [hd]
  ext i j
  simp [referenceMomentumFlip,referencePTCovariance,Matrix.mul_apply,Matrix.diagonal_apply]

def rawRealMoment (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator)
    (i j : Fin 2 × Fin 2) : ℝ :=
  (fockHSInner (quadratureOnSqrt rho.operator rho.positive he i)
    (quadratureOnSqrt rho.operator rho.positive he j)).re

lemma finite_energy_covariance_raw (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (i j : Fin 2 × Fin 2) :
    finiteEnergyCovariance rho he i j=rawRealMoment rho he i j-
      densityQuadratureMean rho he i*densityQuadratureMean rho he j := by
  unfold finiteEnergyCovariance
  rw [centered_hs_moment_eq]
  simp only [rawRealMoment,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero]

lemma normal_moment_diagonal_im (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (s : Fin 2) : (normalMoment rho he s s).im=0 :=
  inner_self_im (𝕜:=ℂ) (hsColumns (annihilationOnSqrt rho.operator rho.positive he s)
    (annihilation_on_sqrt_hs rho.operator rho.positive he s))

/-- Actual first moments: only the reference momentum changes sign. -/
theorem partial_transpose_mean (rho sigma : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (hf : HasFiniteFockEnergy sigma.operator)
    (hPT : HasReferencePartialTranspose rho.operator sigma.operator) :
    densityQuadratureMean sigma hf=referencePTMean (densityQuadratureMean rho he) := by
  have h0 := pt_annihilation_mean_system rho sigma he hf hPT
  have h1 := pt_annihilation_mean_reference rho sigma he hf hPT
  funext i
  rcases i with ⟨s,b⟩
  change densityQuadratureMean sigma hf (s,b)=referenceMomentumSign (s,b)*densityQuadratureMean rho he (s,b)
  apply Complex.ofReal_injective
  push_cast
  rw [quadrature_mean_from_annihilation,quadrature_mean_from_annihilation]
  fin_cases s <;> fin_cases b <;>
    norm_num [referenceMomentumSign,h0,h1,star_star] <;> ring

/-- Symmetric second moments are compared through convergent normal and
anomalous coefficient charts. No product R_i R_j on an arbitrary vector occurs. -/
theorem partial_transpose_raw_moment (rho sigma : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (hf : HasFiniteFockEnergy sigma.operator)
    (hPT : HasReferencePartialTranspose rho.operator sigma.operator) (i j : Fin 2 × Fin 2) :
    rawRealMoment sigma hf i j=referenceMomentumSign i*rawRealMoment rho he i j*referenceMomentumSign j := by
  have hn0 := pt_normal_moment_diagonal rho sigma he hf hPT 0
  have hn1 := pt_normal_moment_diagonal rho sigma he hf hPT 1
  have hm0 := pt_anomalous_moment_system rho sigma he hf hPT
  have hm1 := pt_anomalous_moment_reference rho sigma he hf hPT
  have hn01 := pt_normal_moment_cross rho sigma he hf hPT
  have hm01 := pt_anomalous_moment_cross rho sigma he hf hPT
  have hn10 : normalMoment sigma hf 1 0=anomalousMoment rho he 0 1 := by
    rw [normal_moment_star sigma hf 0 1,hn01,star_star]
  have hm10 : anomalousMoment sigma hf 1 0=star (normalMoment rho he 0 1) :=
    (anomalous_moment_symmetric sigma hf 1 0).trans hm01
  have hnrev := normal_moment_star rho he 0 1
  have hmrev := anomalous_moment_symmetric rho he 1 0
  have hni0 := normal_moment_diagonal_im rho he 0
  have hni1 := normal_moment_diagonal_im rho he 1
  rcases i with ⟨s,b⟩
  rcases j with ⟨t,d⟩
  unfold rawRealMoment
  rw [quadrature_raw_moment_chart,quadrature_raw_moment_chart]
  fin_cases s <;> fin_cases t <;> fin_cases b <;> fin_cases d <;>
    norm_num [referenceMomentumSign,hn0,hn1,hm0,hm1,hn01,hm01,hn10,hm10,
      hnrev,hmrev,Complex.star_def,hni0,hni1] <;> ring

/-- The actual covariance is Lambda V Lambda, for the same two densities. -/
theorem partial_transpose_covariance (rho sigma : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (hf : HasFiniteFockEnergy sigma.operator)
    (hPT : HasReferencePartialTranspose rho.operator sigma.operator) :
    finiteEnergyCovariance sigma hf=referencePTCovariance (finiteEnergyCovariance rho he) := by
  have hm := partial_transpose_mean rho sigma he hf hPT
  funext i j
  change finiteEnergyCovariance sigma hf i j=
    referenceMomentumSign i*finiteEnergyCovariance rho he i j*referenceMomentumSign j
  rw [finite_energy_covariance_raw,finite_energy_covariance_raw,
    partial_transpose_raw_moment rho sigma he hf hPT i j,congrFun hm i,congrFun hm j]
  simp only [referencePTMean]
  ring

/-- Positivity plus the actual PT diagonal derives trace-class membership. -/
theorem positive_existing_pt_trace_class (rho : FockDensity (ℕ × ℕ))
    (T : FockOperator (ℕ × ℕ)) (hPT : HasReferencePartialTranspose rho.operator T)
    (hp : 0≤T) : IsFockTraceClass T := by
  have hd : ∀ p : ℕ × ℕ,inner ℂ (ket p) (T (ket p))=
      inner ℂ (ket p) (rho.operator (ket p)) := fun p=>hPT p.1 p.1 p.2 p.2
  have hs := rho.traceClass
  simpa only [IsFockTraceClass,CFC.abs_of_nonneg T hp,
    CFC.abs_of_nonneg rho.operator rho.positive,hd] using hs

def positivePTDensity (rho : FockDensity (ℕ × ℕ))
    (T : FockOperator (ℕ × ℕ)) (hPT : HasReferencePartialTranspose rho.operator T)
    (hp : 0≤T) : FockDensity (ℕ × ℕ) where
  operator := T
  traceClass := positive_existing_pt_trace_class rho T hPT hp
  positive := hp
  trace_one := (reference_pt_trace hPT).trans rho.trace_one

/-- The original mixed covariance predicate, now with derived PT moments. -/
theorem positive_pt_covariance_transform (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (T : FockOperator (ℕ × ℕ))
    (hPT : HasReferencePartialTranspose rho.operator T) (hp : 0≤T)
    {d : (Fin 2 × Fin 2) → ℝ} {V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ}
    (h : HasFockCovariance rho.operator d V) :
    HasFockCovariance T (referencePTMean d) (referencePTCovariance V) := by
  let sigma := positivePTDensity rho T hPT hp
  have hf : HasFiniteFockEnergy sigma.operator := (reference_pt_finite_energy hPT).mpr he
  have hm := partial_transpose_mean rho sigma he hf hPT
  have hv := partial_transpose_covariance rho sigma he hf hPT
  have hi := mixed_fock_moments_unique h (finite_energy_density_covariance rho he)
  rw [hi.1,hi.2,← hm,← hv]
  exact finite_energy_density_covariance sigma hf

/-- The operator-to-PPT-uncertainty bridge, including off-diagonal entries. -/
theorem positive_pt_quantum_uncertainty (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (T : FockOperator (ℕ × ℕ))
    (hPT : HasReferencePartialTranspose rho.operator T) (hp : 0≤T)
    {d : (Fin 2 × Fin 2) → ℝ} {V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ}
    (h : HasFockCovariance rho.operator d V) :
    Matrix.PosSemidef (fockUncertaintyMatrix (referencePTCovariance V)) := by
  let sigma := positivePTDensity rho T hPT hp
  have hf : HasFiniteFockEnergy sigma.operator := (reference_pt_finite_energy hPT).mpr he
  exact mixed_fock_quantum_uncertainty sigma hf (positive_pt_covariance_transform rho he T hPT hp h)

/-- A violated PT uncertainty matrix excludes positivity of every existing
bounded PT, without assuming a globally continuous PT operation. -/
theorem existing_pt_not_positive_of_uncertainty_violation (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (T : FockOperator (ℕ × ℕ))
    (hPT : HasReferencePartialTranspose rho.operator T)
    {d : (Fin 2 × Fin 2) → ℝ} {V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ}
    (h : HasFockCovariance rho.operator d V)
    (hbad : ¬Matrix.PosSemidef (fockUncertaintyMatrix (referencePTCovariance V))) : ¬0≤T :=
  fun hp=>hbad (positive_pt_quantum_uncertainty rho he T hPT hp h)

end Inflation.Bosonic

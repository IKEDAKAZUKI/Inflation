import Inflation.Bosonic.QuadratureSymmetry
import Inflation.Bosonic.PureLossEnergy

/-! Intrinsic covariance exists for every actual finite-energy mixed density.
Means and centered Hilbert--Schmidt images are constructed from the same CFC
square root, rather than supplied as a Gaussian output assumption. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

lemma fock_hs_inner_sub_right {ι κ : Type*} (A B C : FockSpace ι →L[ℂ] FockSpace κ)
    (hA : IsFockHilbertSchmidt A) (hB : IsFockHilbertSchmidt B) (hC : IsFockHilbertSchmidt C) :
    fockHSInner A (B-C)=fockHSInner A B-fockHSInner A C := by
  simpa only [fockHSInner,ContinuousLinearMap.sub_apply,inner_sub_right] using
    (hs_inner_summable A B hA hB).tsum_sub (hs_inner_summable A C hA hC)

lemma fock_hs_inner_smul_right {ι κ : Type*} (z : ℂ) (A B : FockSpace ι →L[ℂ] FockSpace κ)
    (hA : IsFockHilbertSchmidt A) (hB : IsFockHilbertSchmidt B) :
    fockHSInner A (z • B)=z*fockHSInner A B := by
  simpa only [fockHSInner,ContinuousLinearMap.smul_apply,inner_smul_right] using
    (hs_inner_summable A B hA hB).tsum_mul_left z

lemma density_sqrt_hs {ι : Type*} (rho : FockDensity ι) : IsFockHilbertSchmidt (CFC.sqrt rho.operator) := by
  simpa only [CFC.abs_of_nonneg rho.operator rho.positive] using
    (sqrt_abs_hs rho.operator rho.traceClass).1

lemma density_sqrt_hs_inner {ι : Type*} (rho : FockDensity ι) :
    fockHSInner (CFC.sqrt rho.operator) (CFC.sqrt rho.operator)=1 := by
  have hq : (CFC.sqrt rho.operator).adjoint=CFC.sqrt rho.operator :=
    (CFC.sqrt_nonneg rho.operator).isSelfAdjoint
  rw [hs_inner_eq_trace,hq]
  change fockTrace (CFC.sqrt rho.operator*CFC.sqrt rho.operator)=1
  rw [CFC.sqrt_mul_sqrt_self rho.operator rho.positive,rho.trace_one]

def densityQuadratureMean (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator)
    (i : Fin 2 × Fin 2) : ℝ :=
  (fockHSInner (CFC.sqrt rho.operator) (quadratureOnSqrt rho.operator rho.positive he i)).re

def centeredDensityQuadrature (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator)
    (i : Fin 2 × Fin 2) : FockOperator (ℕ × ℕ) :=
  quadratureOnSqrt rho.operator rho.positive he i-(densityQuadratureMean rho he i:ℂ) • CFC.sqrt rho.operator

def finiteEnergyCovariance (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator)
    (i j : Fin 2 × Fin 2) : ℝ :=
  (fockHSInner (centeredDensityQuadrature rho he i) (centeredDensityQuadrature rho he j)).re

lemma density_mean_as_complex (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator)
    (i : Fin 2 × Fin 2) :
    fockHSInner (CFC.sqrt rho.operator) (quadratureOnSqrt rho.operator rho.positive he i)=
      (densityQuadratureMean rho he i:ℂ) := by
  apply Complex.ext
  · rfl
  · simpa only [Complex.ofReal_im] using
      quadrature_on_sqrt_mean_real rho.operator rho.positive rho.traceClass he i

lemma centered_density_quadrature_hs (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (i : Fin 2 × Fin 2) :
    IsFockHilbertSchmidt (centeredDensityQuadrature rho he i) :=
  hs_sub _ _ (quadrature_on_sqrt_hs rho.operator rho.positive he i)
    (hs_smul _ _ (density_sqrt_hs rho))

lemma centered_density_quadrature_mean (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (i : Fin 2 × Fin 2) :
    fockHSInner (CFC.sqrt rho.operator) (centeredDensityQuadrature rho he i)=0 := by
  rw [centeredDensityQuadrature,fock_hs_inner_sub_right _ _ _ (density_sqrt_hs rho)
    (quadrature_on_sqrt_hs rho.operator rho.positive he i) (hs_smul _ _ (density_sqrt_hs rho)),
    fock_hs_inner_smul_right _ _ _ (density_sqrt_hs rho) (density_sqrt_hs rho),
    density_sqrt_hs_inner,density_mean_as_complex,mul_one,sub_self]

/-- Existence of the ORIGINAL intrinsic mixed covariance predicate, with
actual means and actual centered images, for every finite-energy density. -/
theorem finite_energy_density_covariance (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) :
    HasFockCovariance rho.operator (densityQuadratureMean rho he) (finiteEnergyCovariance rho he) := by
  refine ⟨rho.traceClass,rho.positive,rho.trace_one,centeredDensityQuadrature rho he,
    centered_density_quadrature_hs rho he,?_,centered_density_quadrature_mean rho he,?_⟩
  · intro i k
    simp only [centeredDensityQuadrature,sub_add_cancel]
    exact quadrature_on_sqrt_domain rho.operator rho.positive he i (ket k)
  · intro i j
    rfl

lemma finite_energy_covariance_symmetric (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (i j : Fin 2 × Fin 2) :
    finiteEnergyCovariance rho he i j=finiteEnergyCovariance rho he j i := by
  exact inner_re_symm (𝕜:=ℂ)
    (hsColumns _ (centered_density_quadrature_hs rho he i))
    (hsColumns _ (centered_density_quadrature_hs rho he j))

lemma finite_energy_covariance_diagonal_nonneg (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (i : Fin 2 × Fin 2) :
    0≤finiteEnergyCovariance rho he i i := by
  let x := hsColumns _ (centered_density_quadrature_hs rho he i)
  change 0≤(inner ℂ x x).re
  exact inner_self_nonneg (𝕜:=ℂ)

/-- This applies to every finite-energy input, not just Gaussian inputs. -/
theorem pure_loss_intrinsic_covariance (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (eta : ℝ) (h0 : 0≤eta) (h1 : eta≤1) :
    ∃ d V,HasFockCovariance (pureLossDensity eta h0 h1 rho).operator d V := by
  let out := pureLossDensity eta h0 h1 rho
  have hout : HasFiniteFockEnergy out.operator :=
    (FockTraceClass.pure_loss_energy_bound eta h0 h1 (FockTraceClass.ofDensity rho) rho.positive he).1
  exact ⟨densityQuadratureMean out hout,finiteEnergyCovariance out hout,
    finite_energy_density_covariance out hout⟩

theorem source_tmsv_loss_intrinsic_covariance (n eta : ℝ) (hn : 0<n) (h0 : 0≤eta) (h1 : eta≤1) :
    ∃ d V,HasFockCovariance (pureLossDensity eta h0 h1 (sourceTMSV n hn)).operator d V :=
  pure_loss_intrinsic_covariance (sourceTMSV n hn) (source_tmsv_energy_sum n hn).summable eta h0 h1

/-- A positive existing trace-class PT gets genuine mixed covariance from
transferred finite energy. No existence or norm continuity of global PT is used. -/
theorem positive_pt_intrinsic_covariance (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (T : FockTraceClass (ℕ × ℕ))
    (hPT : HasReferencePartialTranspose rho.operator T.val) (hp : 0≤T.val) :
    ∃ d V,HasFockCovariance T.val d V := by
  let pt : FockDensity (ℕ × ℕ) := {
    operator:=T.val
    traceClass:=T.property
    positive:=hp
    trace_one:=(reference_pt_trace hPT).trans rho.trace_one }
  have henergy : HasFiniteFockEnergy pt.operator := (reference_pt_finite_energy hPT).mpr he
  exact ⟨densityQuadratureMean pt henergy,finiteEnergyCovariance pt henergy,
    finite_energy_density_covariance pt henergy⟩

end Inflation.Bosonic

import Mukanov.Bosonic.FiniteEnergyCovariance
import Mukanov.Bosonic.HilbertSchmidtGram
import Mukanov.Bosonic.FockTensor
import Mukanov.Bosonic.PureLossMixedOutput

/-! Centering of actual noisy outputs is proved from their coefficients,
not imported as a Gaussian covariance assignment or a pure-state hypothesis. -/
noncomputable section
namespace Mukanov.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

def HasNoAdjacentFockCoherence (rho : FockOperator (ℕ × ℕ)) : Prop :=
  ∀ side p,inner ℂ (ket (fockRaise side p)) (rho (ket p))=0

lemma fock_hs_inner_conj_symm {ι κ : Type*} (A B : FockSpace ι →L[ℂ] FockSpace κ)
    (hA : IsFockHilbertSchmidt A) (hB : IsFockHilbertSchmidt B) :
    fockHSInner B A=star (fockHSInner A B) :=
  (inner_conj_symm (𝕜:=ℂ) (hsColumns B hB) (hsColumns A hA)).symm

lemma fock_hs_inner_add_right {ι κ : Type*} (A B C : FockSpace ι →L[ℂ] FockSpace κ)
    (hA : IsFockHilbertSchmidt A) (hB : IsFockHilbertSchmidt B) (hC : IsFockHilbertSchmidt C) :
    fockHSInner A (B+C)=fockHSInner A B+fockHSInner A C := by
  simpa only [fockHSInner,ContinuousLinearMap.add_apply,inner_add_right] using
    (hs_inner_summable A B hA hB).tsum_add (hs_inner_summable A C hA hC)

lemma annihilation_mean_zero_of_no_adjacent (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (hno : HasNoAdjacentFockCoherence rho.operator) (side : Fin 2) :
    fockHSInner (CFC.sqrt rho.operator) (annihilationOnSqrt rho.operator rho.positive he side)=0 := by
  have hq : (CFC.sqrt rho.operator).adjoint=CFC.sqrt rho.operator :=
    (CFC.sqrt_nonneg rho.operator).isSelfAdjoint
  rw [fock_hs_inner_adjoint_flip _ _ (density_sqrt_hs rho)
    (annihilation_on_sqrt_hs rho.operator rho.positive he side),fockHSInner]
  apply Eq.trans (tsum_congr (g:=fun _ : ℕ × ℕ=>(0:ℂ)) ?_) tsum_zero
  intro p
  rw [hq]
  change inner ℂ ((fockRowOperator _ _).adjoint (ket p)) (CFC.sqrt rho.operator (ket p))=0
  rw [fock_row_operator_adjoint_ket,annihilationSqrtRows,inner_smul_left,Complex.conj_ofReal,
    density_sqrt_row_gram rho.positive,hno side p,mul_zero]

lemma creation_mean_zero_of_no_adjacent (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (hno : HasNoAdjacentFockCoherence rho.operator) (side : Fin 2) :
    fockHSInner (CFC.sqrt rho.operator) (creationOnSqrt rho.operator rho.positive he side)=0 := by
  have hpair : fockHSInner (CFC.sqrt rho.operator) (creationOnSqrt rho.operator rho.positive he side)=
      fockHSInner (annihilationOnSqrt rho.operator rho.positive he side) (CFC.sqrt rho.operator) := by
    apply tsum_congr
    intro p
    exact ladder_image_pairing side (annihilation_on_sqrt_domain rho.operator rho.positive he side (ket p))
      (creation_on_sqrt_domain rho.operator rho.positive he side (ket p))
  rw [hpair,fock_hs_inner_conj_symm _ _ (density_sqrt_hs rho)
    (annihilation_on_sqrt_hs rho.operator rho.positive he side),
    annihilation_mean_zero_of_no_adjacent rho he hno side,star_zero]

lemma density_mean_zero_of_no_adjacent (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (hno : HasNoAdjacentFockCoherence rho.operator) :
    densityQuadratureMean rho he=0 := by
  funext i
  have hQ := density_sqrt_hs rho
  have hA := annihilation_on_sqrt_hs rho.operator rho.positive he i.1
  have hC := creation_on_sqrt_hs rho.operator rho.positive he i.1
  have ha := annihilation_mean_zero_of_no_adjacent rho he hno i.1
  have hc := creation_mean_zero_of_no_adjacent rho he hno i.1
  unfold densityQuadratureMean quadratureOnSqrt
  split_ifs
  · rw [fock_hs_inner_smul_right _ _ _ hQ (hs_add _ _ hA hC).1,
      fock_hs_inner_add_right _ _ _ hQ hA hC,ha,hc]
    simp
  · rw [fock_hs_inner_smul_right _ _ _ hQ (hs_sub _ _ hC hA),
      fock_hs_inner_sub_right _ _ _ hQ hC hA,hc,ha]
    simp

lemma no_adjacent_centered_covariance (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (hno : HasNoAdjacentFockCoherence rho.operator) :
    HasFockCovariance rho.operator 0 (finiteEnergyCovariance rho he) := by
  simpa only [density_mean_zero_of_no_adjacent rho he hno] using finite_energy_density_covariance rho he

lemma schmidt_density_no_adjacent (c : ℕ → ℝ) (hc : Summable c) (hn : ∀ k,0≤c k) :
    HasNoAdjacentFockCoherence (schmidtDensity c) := by
  intro side p
  rcases p with ⟨m,n⟩
  rw [schmidtDensity,rank_one_coefficient]
  by_cases heq : m=n
  · subst n
    by_cases hs : side=0 <;>
      simp [fockRaise,hs,schmidt_vector_coefficient c hc hn]
  · rw [schmidt_vector_coefficient c hc hn m n,if_neg heq,star_zero,zero_mul]

lemma source_tmsv_no_adjacent (n : ℝ) (hn : 0<n) :
    HasNoAdjacentFockCoherence (sourceTMSV n hn).operator :=
  schmidt_density_no_adjacent _ (tmsv_coefficient_sum (tmsv_parameter_range hn).1.le
    (tmsv_parameter_range hn).2).summable (tmsv_coefficient_nonneg (tmsv_parameter_range hn).1.le)

namespace FockTraceClass

/-- No-adjacent-coherence is preserved by the literal infinite Kraus series,
without a Gaussianity or pure-state restriction on the input. -/
theorem pure_loss_no_adjacent (eta : ℝ) (h0 : 0≤eta) (h1 : eta≤1)
    (T : FockTraceClass (ℕ × ℕ)) (hno : HasNoAdjacentFockCoherence T.val) :
    HasNoAdjacentFockCoherence (pureLoss eta h0 h1 T).val := by
  intro side p
  rcases p with ⟨m,n⟩
  by_cases hs : side=0
  · simp only [fockRaise,if_pos hs]
    have hh := pure_loss_coefficient eta h0 h1 T (m+1) m n n
    have hz : ∀ ell : ℕ,inner ℂ (ket (m+1+ell,n)) (T.val (ket (m+ell,n)))=0 := by
      intro ell
      simpa only [fockRaise,if_pos hs,Nat.add_right_comm m 1 ell] using hno side (m+ell,n)
    have he := hh.tsum_eq.symm
    simpa only [hz,mul_zero,tsum_zero] using he
  · simp only [fockRaise,if_neg hs]
    have hh := pure_loss_coefficient eta h0 h1 T m m (n+1) n
    have hz : ∀ ell : ℕ,inner ℂ (ket (m+ell,n+1)) (T.val (ket (m+ell,n)))=0 := by
      intro ell
      simpa only [fockRaise,if_neg hs] using hno side (m+ell,n)
    have he := hh.tsum_eq.symm
    simpa only [hz,mul_zero,tsum_zero] using he

end FockTraceClass

/-- The SAME source TMSV and actual noisy output have a centered intrinsic
mixed covariance; no matrix assignment substitutes for the quadrature domains. -/
theorem source_tmsv_loss_centered_covariance (n eta : ℝ) (hn : 0<n) (h0 : 0≤eta) (h1 : eta≤1) :
    ∃ V,HasFockCovariance (pureLossDensity eta h0 h1 (sourceTMSV n hn)).operator 0 V := by
  let out := pureLossDensity eta h0 h1 (sourceTMSV n hn)
  have he : HasFiniteFockEnergy out.operator := (FockTraceClass.source_tmsv_loss_energy n eta hn h0 h1).1
  have hno : HasNoAdjacentFockCoherence out.operator :=
    FockTraceClass.pure_loss_no_adjacent eta h0 h1 (FockTraceClass.ofDensity (sourceTMSV n hn))
      (source_tmsv_no_adjacent n hn)
  exact ⟨finiteEnergyCovariance out he,no_adjacent_centered_covariance out he hno⟩

/-- Intrinsic centered covariance exists on a genuinely mixed output, while
the old pure-covariance predicate is correctly false for that very operator. -/
theorem source_tmsv_loss_mixed_centered_covariance (n eta : ℝ) (hn : 0<n)
    (h0 : 0<eta) (h1 : eta<1) :
    ∃ V,HasFockCovariance (pureLossDensity eta h0.le h1.le (sourceTMSV n hn)).operator 0 V ∧
      ¬HasPureFockCovariance (pureLossDensity eta h0.le h1.le (sourceTMSV n hn)).operator V := by
  obtain ⟨V,hV⟩ := source_tmsv_loss_centered_covariance n eta hn h0.le h1.le
  refine ⟨V,hV,?_⟩
  exact FockTraceClass.tmsv_loss_output_not_pure_covariance h0 h1
    (tmsv_parameter_range hn).1 (tmsv_parameter_range hn).2 V

end Mukanov.Bosonic

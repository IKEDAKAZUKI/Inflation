import Inflation.Bosonic.QuantumUncertainty

/-! Absolutely convergent coefficient charts for actual first and second
moments. Anomalous moments are first-ladder Hilbert--Schmidt pairings,
not unjustified strong products of unbounded operators. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

def fockLadderWeight (s : Fin 2) (p : ℕ × ℕ) : ℝ :=
  Real.sqrt ((fockOccupation s p:ℝ)+1)

def annihilationMean (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator)
    (s : Fin 2) : ℂ :=
  fockHSInner (CFC.sqrt rho.operator) (annihilationOnSqrt rho.operator rho.positive he s)

def normalMoment (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator)
    (s t : Fin 2) : ℂ :=
  fockHSInner (annihilationOnSqrt rho.operator rho.positive he s)
    (annihilationOnSqrt rho.operator rho.positive he t)

def anomalousMoment (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator)
    (s t : Fin 2) : ℂ :=
  fockHSInner (creationOnSqrt rho.operator rho.positive he s)
    (annihilationOnSqrt rho.operator rho.positive he t)

lemma fock_row_inner_hasSum {ι κ : Type*} (r s : ι → FockSpace κ)
    (hr : Summable (fun p=>‖r p‖^2)) (hs : Summable (fun p=>‖s p‖^2)) :
    HasSum (fun p=>inner ℂ (s p) (r p))
      (fockHSInner (fockRowOperator r hr) (fockRowOperator s hs)) := by
  let R := fockRowOperator r hr
  let S := fockRowOperator s hs
  have hR := (fock_row_operator_hs r hr).1
  have hS := (fock_row_operator_hs s hs).1
  have h : HasSum (fun p=>inner ℂ (S.adjoint (ket p)) (R.adjoint (ket p)))
      (fockHSInner S.adjoint R.adjoint) :=
    (hs_inner_summable S.adjoint R.adjoint (hs_adjoint S hS).1 (hs_adjoint R hR).1).hasSum
  rw [← fock_hs_inner_adjoint_flip R S hR hS] at h
  simpa only [R,S,fock_row_operator_adjoint_ket] using h

lemma density_sqrt_as_rows (rho : FockDensity (ℕ × ℕ)) :
    CFC.sqrt rho.operator=fockRowOperator (fun p=>CFC.sqrt rho.operator (ket p))
      (density_sqrt_hs rho) := by
  ext x p
  exact (density_sqrt_row_pair p x).symm

theorem annihilation_mean_series (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (s : Fin 2) :
    HasSum (fun p=>(fockLadderWeight s p:ℂ)*
      inner ℂ (ket (fockRaise s p)) (rho.operator (ket p))) (annihilationMean rho he s) := by
  have h := fock_row_inner_hasSum (fun p=>CFC.sqrt rho.operator (ket p))
    (annihilationSqrtRows rho.operator s) (density_sqrt_hs rho)
    (annihilation_sqrt_rows_summable rho.positive he s)
  rw [← density_sqrt_as_rows rho] at h
  simpa only [annihilationSqrtRows,inner_smul_left,Complex.conj_ofReal,
    density_sqrt_row_gram rho.positive,fockLadderWeight,annihilationMean,annihilationOnSqrt] using h

theorem normal_moment_series (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (s t : Fin 2) :
    HasSum (fun p=>(fockLadderWeight s p:ℂ)*(fockLadderWeight t p:ℂ)*
      inner ℂ (ket (fockRaise t p)) (rho.operator (ket (fockRaise s p)))) (normalMoment rho he s t) := by
  have h := fock_row_inner_hasSum (annihilationSqrtRows rho.operator s)
    (annihilationSqrtRows rho.operator t) (annihilation_sqrt_rows_summable rho.positive he s)
    (annihilation_sqrt_rows_summable rho.positive he t)
  simpa only [annihilationSqrtRows,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,density_sqrt_row_gram rho.positive,fockLadderWeight,
    normalMoment,annihilationOnSqrt,mul_assoc,mul_left_comm] using h

lemma creation_sqrt_rows_raise (rho : FockOperator (ℕ × ℕ)) (s : Fin 2) (p : ℕ × ℕ) :
    creationSqrtRows rho s (fockRaise s p)=(fockLadderWeight s p:ℂ) • CFC.sqrt rho (ket p) := by
  simp only [creationSqrtRows,fock_occupation_raise,Nat.add_eq_zero_iff,one_ne_zero,
    and_false,if_false,fock_lower_raise,Nat.cast_add,Nat.cast_one,fockLadderWeight]

theorem anomalous_moment_series (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (s t : Fin 2) :
    HasSum (fun p=>(fockLadderWeight s p:ℂ)*(fockLadderWeight t (fockRaise s p):ℂ)*
      inner ℂ (ket (fockRaise t (fockRaise s p))) (rho.operator (ket p))) (anomalousMoment rho he s t) := by
  have h := fock_row_inner_hasSum (creationSqrtRows rho.operator s)
    (annihilationSqrtRows rho.operator t) (creation_sqrt_rows_summable rho.positive he s)
    (annihilation_sqrt_rows_summable rho.positive he t)
  have hz : ∀ p,p ∉ Set.range (fockRaise s) →
      inner ℂ (annihilationSqrtRows rho.operator t p) (creationSqrtRows rho.operator s p)=0 := by
    intro p hp
    simp only [creationSqrtRows,fock_occupation_zero_of_not_range s p hp,if_true,inner_zero_right]
  have hr := ((fock_raise_injective s).hasSum_iff hz).mpr h
  simpa only [Function.comp_def,creation_sqrt_rows_raise,annihilationSqrtRows,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,density_sqrt_row_gram rho.positive,
    fockLadderWeight,anomalousMoment,creationOnSqrt,annihilationOnSqrt,mul_assoc,mul_left_comm] using hr

lemma density_coefficient_star (rho : FockDensity (ℕ × ℕ)) (p q : ℕ × ℕ) :
    star (inner ℂ (ket p) (rho.operator (ket q)))=inner ℂ (ket q) (rho.operator (ket p)) := by
  simp only [Complex.star_def,inner_conj_symm]
  have hsa : rho.operator.adjoint=rho.operator := rho.positive.isSelfAdjoint
  nth_rw 1 [← hsa]
  rw [ContinuousLinearMap.adjoint_inner_left]

lemma normal_moment_star (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (s t : Fin 2) :
    normalMoment rho he t s=star (normalMoment rho he s t) :=
  fock_hs_inner_conj_symm _ _ (annihilation_on_sqrt_hs rho.operator rho.positive he s)
    (annihilation_on_sqrt_hs rho.operator rho.positive he t)

theorem anomalous_moment_symmetric (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (s t : Fin 2) :
    anomalousMoment rho he s t=anomalousMoment rho he t s := by
  have h : anomalousMoment rho he 0 1=anomalousMoment rho he 1 0 := by
    apply tsum_congr
    intro k
    exact cross_anomalous_pairing
      (creation_on_sqrt_domain rho.operator rho.positive he 0 (ket k))
      (creation_on_sqrt_domain rho.operator rho.positive he 1 (ket k))
      (annihilation_on_sqrt_domain rho.operator rho.positive he 0 (ket k))
      (annihilation_on_sqrt_domain rho.operator rho.positive he 1 (ket k))
  fin_cases s <;> fin_cases t
  · rfl
  · exact h
  · exact h.symm
  · rfl

lemma creation_mean_conjugate (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (s : Fin 2) :
    fockHSInner (CFC.sqrt rho.operator) (creationOnSqrt rho.operator rho.positive he s)=
      star (annihilationMean rho he s) := by
  unfold annihilationMean
  rw [← fock_hs_inner_conj_symm _ _ (density_sqrt_hs rho)
    (annihilation_on_sqrt_hs rho.operator rho.positive he s)]
  apply tsum_congr
  intro k
  exact ladder_image_pairing s (annihilation_on_sqrt_domain rho.operator rho.positive he s (ket k))
    (creation_on_sqrt_domain rho.operator rho.positive he s (ket k))

theorem quadrature_mean_from_annihilation (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (s b : Fin 2) :
    (densityQuadratureMean rho he (s,b):ℂ)=
      if b=0 then ((Real.sqrt 2/2:ℝ):ℂ)*(annihilationMean rho he s+star (annihilationMean rho he s))
      else Complex.I*((Real.sqrt 2/2:ℝ):ℂ)*(star (annihilationMean rho he s)-annihilationMean rho he s) := by
  rw [← density_mean_as_complex]
  unfold quadratureOnSqrt
  split_ifs
  · rw [fock_hs_inner_smul_right _ _ _ (density_sqrt_hs rho)
      (hs_add _ _ (annihilation_on_sqrt_hs rho.operator rho.positive he s)
      (creation_on_sqrt_hs rho.operator rho.positive he s)).1,
      fock_hs_inner_add_right _ _ _ (density_sqrt_hs rho)
      (annihilation_on_sqrt_hs rho.operator rho.positive he s)
      (creation_on_sqrt_hs rho.operator rho.positive he s),creation_mean_conjugate]
    rfl
  · rw [fock_hs_inner_smul_right _ _ _ (density_sqrt_hs rho)
      (hs_sub _ _ (creation_on_sqrt_hs rho.operator rho.positive he s)
      (annihilation_on_sqrt_hs rho.operator rho.positive he s)),
      fock_hs_inner_sub_right _ _ _ (density_sqrt_hs rho)
      (creation_on_sqrt_hs rho.operator rho.positive he s)
      (annihilation_on_sqrt_hs rho.operator rho.positive he s),creation_mean_conjugate]
    rfl

end Inflation.Bosonic

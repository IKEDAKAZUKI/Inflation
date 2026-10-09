import Inflation.Bosonic.PreparedOutputCovariance
import Inflation.Bosonic.SqueezingChannel

/-! Actual first and second moments of the original number vacuum. Its CFC
square root and quadrature images are evaluated in the same Fock basis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal
open FockTraceClass

def numberVacuumDensity : FockDensity ℕ :=
  ⟨numberVacuum.val, numberVacuum.property, number_vacuum_density.1, number_vacuum_density.2⟩

lemma number_vacuum_one_mode_energy : HasFiniteOneModeEnergy numberVacuumDensity.operator := by
  have hd (k : ℕ) : fockDiagonal numberVacuumDensity.operator k = if k = 0 then 1 else 0 := by
    by_cases h : k = 0
    · subst k
      simp [fockDiagonal, numberVacuumDensity, numberVacuum]
    · simp [fockDiagonal, numberVacuumDensity, numberVacuum, rankOneOp_val, rankOne_apply,
        ket_inner, ket_apply, h, Ne.symm h]
  have he : (fun k : ℕ => ((k : ℝ)+1) * fockDiagonal numberVacuumDensity.operator k) =
      fun k : ℕ => if k = 0 then 1 else 0 := by
    funext k
    rw [hd]
    split_ifs with h <;> simp [h]
  rw [HasFiniteOneModeEnergy, he]
  exact (hasSum_ite_eq 0 (1 : ℝ)).summable

@[simp] lemma number_vacuum_sqrt :
    CFC.sqrt numberVacuumDensity.operator = rankOne ℂ (ket 0) (ket 0) :=
  fock_rank_one_sqrt (ket 0) (ket_norm 0)

def vacuumQuadratureVector (j : Fin 2) : FockSpace ℕ :=
  if j = 0 then ((Real.sqrt 2 / 2 : ℝ) : ℂ) • ket 1
  else (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) • ket 1

lemma one_mode_quadrature_coefficient_smul (j : Fin 2) (c : ℂ) (x : FockSpace ℕ) (k : ℕ) :
    oneModeQuadratureCoefficient j (c • x) k = c * oneModeQuadratureCoefficient j x k := by
  fin_cases j <;> cases k <;>
    simp [oneModeQuadratureCoefficient, oneModeAnnihilationCoefficient, oneModeCreationCoefficient] <;> ring

lemma vacuum_quadrature_graph (j : Fin 2) :
    HasOneModeQuadratureImage j (ket 0) (vacuumQuadratureVector j) := by
  intro k
  fin_cases j <;> cases k with
  | zero => simp [vacuumQuadratureVector, oneModeQuadratureCoefficient,
      oneModeAnnihilationCoefficient, oneModeCreationCoefficient, ket_apply]
  | succ k =>
    cases k <;> simp [vacuumQuadratureVector, oneModeQuadratureCoefficient,
      oneModeAnnihilationCoefficient, oneModeCreationCoefficient, ket_apply]

lemma vacuum_quadrature_sqrt_operator (j : Fin 2) :
    oneModeQuadratureOnSqrt numberVacuumDensity.operator numberVacuumDensity.positive
      number_vacuum_one_mode_energy j = rankOne ℂ (vacuumQuadratureVector j) (ket 0) := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext k
  have h := one_mode_quadrature_sqrt_domain numberVacuumDensity.operator numberVacuumDensity.positive
    number_vacuum_one_mode_energy j x k
  rw [number_vacuum_sqrt, rankOne_apply, one_mode_quadrature_coefficient_smul] at h
  simpa only [rankOne_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    vacuum_quadrature_graph j k] using h

lemma number_vacuum_mean (j : Fin 2) :
    oneModeMean numberVacuumDensity number_vacuum_one_mode_energy j = 0 := by
  rw [oneModeMean, number_vacuum_sqrt, vacuum_quadrature_sqrt_operator,
    fock_rank_one_hs_inner, ket_norm]
  fin_cases j <;> simp [vacuumQuadratureVector, inner_smul_right]

lemma number_vacuum_covariance (j k : Fin 2) :
    oneModeCovariance numberVacuumDensity number_vacuum_one_mode_energy j k =
      if j = k then 1/2 else 0 := by
  rw [oneModeCovariance, number_vacuum_mean, number_vacuum_mean, zero_mul, sub_zero,
    oneModeRawGram, vacuum_quadrature_sqrt_operator, vacuum_quadrature_sqrt_operator,
    fock_rank_one_hs_inner, ket_norm]
  have hw (i : Fin 2) : vacuumQuadratureVector i =
      (if i = 0 then ((Real.sqrt 2 / 2 : ℝ) : ℂ)
       else Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) • ket 1 := by
    unfold vacuumQuadratureVector
    split_ifs <;> rfl
  rw [hw j, hw k, inner_smul_left, inner_smul_right]
  simp only [inner_self_eq_norm_sq_to_K, ket_norm, one_pow, Complex.ofReal_one, mul_one]
  fin_cases j <;> fin_cases k <;>
    norm_num [map_mul, map_div, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.mul_re, Complex.mul_im] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end Inflation.Bosonic

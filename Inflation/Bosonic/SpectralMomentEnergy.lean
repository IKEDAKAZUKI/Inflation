import Inflation.Bosonic.PurificationCovariance
import Inflation.Bosonic.QuadratureMomentChart

/-! Exact oscillator energy from the actual second-moment chart.
All spectral series and their rearrangements retain summability witnesses. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

lemma normal_moment_number_sum (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (s : Fin 2) :
    HasSum (fun p => (fockOccupation s p : ℝ) * fockDiagonal rho.operator p)
      (normalMoment rho he s s).re := by
  have h := Complex.reCLM.hasSum (normal_moment_series rho he s s)
  have hg : ∀ p, ((fockLadderWeight s p : ℂ) * (fockLadderWeight s p : ℂ) *
      inner ℂ (ket (fockRaise s p)) (rho.operator (ket (fockRaise s p)))).re =
      ((fockOccupation s p : ℝ)+1) * fockDiagonal rho.operator (fockRaise s p) := by
    intro p
    rw [← Complex.ofReal_mul, ← sq, fockLadderWeight,
      Real.sq_sqrt (by positivity)]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, fockDiagonal]
  apply ((fock_raise_injective s).hasSum_iff
    (f := fun p => (fockOccupation s p : ℝ) * fockDiagonal rho.operator p)
    (fun p hp => by rw [fock_occupation_zero_of_not_range s p hp]; simp)).mp
  simpa only [Function.comp_def, fock_occupation_raise, Nat.cast_add, Nat.cast_one, hg,
    Complex.reCLM_apply] using h

lemma density_diagonal_sum_one (rho : FockDensity (ℕ × ℕ)) :
    HasSum (fun p => fockDiagonal rho.operator p) 1 := by
  have h := Complex.reCLM.hasSum (positive_trace_diagonal_summable _ rho.positive rho.traceClass).hasSum
  change HasSum (fun p => fockDiagonal rho.operator p) (fockTrace rho.operator).re at h
  simpa only [rho.trace_one, Complex.one_re] using h

/-- The same positive spectral energy, without truncating its definition. -/
theorem spectral_energy_moment_sum (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) :
    HasSum (fun p => fockEnergyWeight p * fockDiagonal rho.operator p)
      ((normalMoment rho he 0 0).re + (normalMoment rho he 1 1).re + 1) := by
  have h := ((normal_moment_number_sum rho he 0).add (normal_moment_number_sum rho he 1)).add
    (density_diagonal_sum_one rho)
  convert! h using 1
  funext p
  simp only [fockOccupation, fockEnergyWeight, ite_true, show (1 : Fin 2) ≠ 0 by decide, if_false]
  ring

lemma spectral_energy_intrinsic_trace (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) :
    (normalMoment rho he 0 0).re + (normalMoment rho he 1 1).re + 1 =
      (∑ i, (finiteEnergyCovariance rho he i i + (densityQuadratureMean rho he i)^2)) / 2 := by
  simp only [purification_intrinsic_covariance_raw, pow_two, sub_add_cancel,
    Fintype.sum_prod_type, Fin.sum_univ_two, quadrature_raw_moment_chart,
    ite_true, show (1 : Fin 2) ≠ 0 by decide, if_false]
  ring

/-- Exact energy for any actual covariance, with the original spectral weight. -/
theorem spectral_energy_of_covariance (rho : FockDensity (ℕ × ℕ))
    (d : (Fin 2 × Fin 2) → ℝ)
    (V : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℝ)
    (hV : HasFockCovariance rho.operator d V) :
    HasSum (fun p => fockEnergyWeight p * fockDiagonal rho.operator p)
      ((∑ i : Fin 2 × Fin 2, (V i i + (d i)^2)) / 2) := by
  have he := covariance_implies_finite_energy hV
  obtain ⟨hd, hc⟩ := mixed_fock_moments_unique hV (finite_energy_density_covariance rho he)
  rw [hd, hc]
  rw [← spectral_energy_intrinsic_trace rho he]
  exact spectral_energy_moment_sum rho he

end Inflation.Bosonic

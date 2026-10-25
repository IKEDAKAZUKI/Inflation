import Inflation.Modulation.EndpointAlgebra
import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! One-variable analytic series and derivative coefficients for the explicit
endpoint construction. All sums are used inside their proved convergence disks. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Filter Topology Set FormalMultilinearSeries
open scoped ENNReal NNReal

abbrev ComplexSeries := FormalMultilinearSeries ℂ ℂ ℂ

def scalarDerivativeSeries (p : ComplexSeries) : ComplexSeries :=
  (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).compFormalMultilinearSeries p.derivSeries

@[simp] theorem scalarDerivativeSeries_coeff (p : ComplexSeries) (n : ℕ) :
    (scalarDerivativeSeries p).coeff n=(n+1 : ℂ)*p.coeff (n+1) := by
  change p.derivSeries.coeff n 1=_
  rw [FormalMultilinearSeries.derivSeries_coeff_one]
  simp [nsmul_eq_mul]

theorem scalarDerivativeSeries_hasSeries {f : ℂ → ℂ} {p : ComplexSeries} {R : ℝ≥0∞}
    (h : HasFPowerSeriesOnBall f p 0 R) :
    HasFPowerSeriesOnBall (deriv f) (scalarDerivativeSeries p) 0 R := by
  exact (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).comp_hasFPowerSeriesOnBall h.fderiv

theorem scalarSeries_hasSum {f : ℂ → ℂ} {p : ComplexSeries} {R : ℝ≥0∞}
    (h : HasFPowerSeriesOnBall f p 0 R) {z : ℂ} (hz : ‖z‖ₑ<R) :
    HasSum (fun n : ℕ => p.coeff n*z^n) (f z) := by
  have hs := h.hasSum (show z ∈ Metric.eball (0 : ℂ) R by simpa using hz)
  simpa only [zero_add,FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul,mul_comm] using hs

/-- An ordinary hypergeometric series has radius at least one, including
all terminating numerator cases. -/
theorem ordinaryHypergeometric_radius_ge_one (a b c : ℂ) :
    1≤(ordinaryHypergeometricSeries ℂ a b c).radius := by
  by_cases ha : ∃ k : ℕ,a=-(k : ℂ)
  · obtain ⟨k,rfl⟩ := ha
    rw [ordinaryHypergeometric_radius_top_of_neg_nat₁]
    exact le_top
  by_cases hb : ∃ k : ℕ,b=-(k : ℂ)
  · obtain ⟨k,rfl⟩ := hb
    rw [ordinaryHypergeometric_radius_top_of_neg_nat₂]
    exact le_top
  by_cases hc : ∃ k : ℕ,c=-(k : ℂ)
  · obtain ⟨k,rfl⟩ := hc
    rw [ordinaryHypergeometric_radius_top_of_neg_nat₃]
    exact le_top
  have habc : ∀ k : ℕ,(k : ℂ) ≠ -a ∧ (k : ℂ) ≠ -b ∧ (k : ℂ) ≠ -c := by
    intro k
    refine ⟨?_,?_,?_⟩
    · intro hk
      apply ha; exact ⟨k,by linear_combination hk⟩
    · intro hk
      apply hb; exact ⟨k,by linear_combination hk⟩
    · intro hk
      apply hc; exact ⟨k,by linear_combination hk⟩
  rw [ordinaryHypergeometricSeries_radius_eq_one ℂ a b c habc]

theorem ordinaryHypergeometric_hasSeries (a b c : ℂ) :
    HasFPowerSeriesOnBall (ordinaryHypergeometric a b c : ℂ → ℂ)
      (ordinaryHypergeometricSeries ℂ a b c) 0 1 := by
  have h := ordinaryHypergeometric_radius_ge_one a b c
  exact ((ordinaryHypergeometricSeries ℂ a b c).hasFPowerSeriesOnBall
    (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞)<1) h)).mono (by norm_num) h

/-- The recurrence remains valid when a numerator coefficient vanishes. -/
theorem ordinaryHypergeometric_coefficient_recurrence (a b c : ℂ)
    (hc : ∀ k : ℕ,c ≠ -(k : ℂ)) (n : ℕ) :
    ((n+1 : ℂ)*(n+c))*ordinaryHypergeometricCoefficient a b c (n+1)=
      ((n+a)*(n+b))*ordinaryHypergeometricCoefficient a b c n := by
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn : (n+1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hp : (ascPochhammer ℂ n).eval c ≠ 0 := by
    intro hz
    obtain ⟨k,hk,he⟩ := (ascPochhammer_eval_eq_zero_iff n c).mp hz
    exact hc k (by linear_combination he)
  have hnc : n+c ≠ 0 := by
    intro he
    exact hc n (by linear_combination he)
  simp only [ordinaryHypergeometricCoefficient,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one,ascPochhammer_succ_eval]
  field_simp [hf,hn,hp,hnc,show c+(n : ℂ) ≠ 0 by simpa only [add_comm] using hnc]
  ; ring

end Inflation.Modulation

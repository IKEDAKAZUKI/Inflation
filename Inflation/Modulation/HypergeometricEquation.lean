import Inflation.Modulation.ScalarSeries

/-! The differential equation of the convergent hypergeometric sum, including
terminating numerator cases. This supplies the endpoint series' actual ODE. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open FormalMultilinearSeries Filter Topology Set
open scoped ENNReal NNReal

/-- Recurrence-to-function identity inside a proved analytic disk. -/
theorem scalarSeries_second_order_equation (f : ℂ → ℂ) (p : ComplexSeries)
    (R : ℝ≥0∞) (h : HasFPowerSeriesOnBall f p 0 R) (a b c : ℂ)
    (hrec : ∀ n : ℕ,((n+1 : ℂ)*(n+c))*p.coeff (n+1)=
      ((n+a)*(n+b))*p.coeff n) {z : ℂ} (hz : ‖z‖ₑ<R) :
    z*(1-z)*deriv (deriv f) z+(c-(a+b+1)*z)*deriv f z-a*b*f z=0 := by
  have h0 := scalarSeries_hasSum h hz
  have h1 := scalarSeries_hasSum (scalarDerivativeSeries_hasSeries h) hz
  have h2 := scalarSeries_hasSum (scalarDerivativeSeries_hasSeries
    (scalarDerivativeSeries_hasSeries h)) hz
  simp only [scalarDerivativeSeries_coeff] at h1 h2
  have hz1 : HasSum (fun n : ℕ => (n : ℂ)*p.coeff n*z^n) (z*deriv f z) := by
    apply (hasSum_nat_add_iff' 1).mp
    simpa only [Finset.sum_range_one,Nat.cast_zero,zero_mul,sub_zero,Nat.cast_add,
      Nat.cast_one,pow_succ,mul_assoc,mul_comm,mul_left_comm] using h1.mul_left z
  have hz2 : HasSum (fun n : ℕ => (n : ℂ)*((n : ℂ)-1)*p.coeff n*z^n)
      (z^2*deriv (deriv f) z) := by
    apply (hasSum_nat_add_iff' 2).mp
    have ht := h2.mul_left (z^2)
    convert! ht using 1
    · funext n
      simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,pow_add]
      ring
    · simp [Finset.sum_range_succ]
  have hzd2 : HasSum (fun n : ℕ => (n : ℂ)*(n+1)*p.coeff (n+1)*z^n)
      (z*deriv (deriv f) z) := by
    apply (hasSum_nat_add_iff' 1).mp
    have ht := h2.mul_left z
    convert! ht using 1
    · funext n
      simp only [Nat.cast_add,Nat.cast_one,pow_succ]
      ring
    · simp
  have hs := ((hzd2.add (h1.mul_left c)).sub
    ((hz2.add (hz1.mul_left (a+b+1))).add (h0.mul_left (a*b))))
  have hzsum : HasSum (fun _ : ℕ => (0 : ℂ))
      ((z*deriv (deriv f) z+c*deriv f z)-
        ((z^2*deriv (deriv f) z+(a+b+1)*(z*deriv f z))+a*b*f z)) := by
    apply hs.congr_fun
    intro n
    have he := congrArg (fun w : ℂ => w*z^n) (hrec n)
    linear_combination -he
  have he := hzsum.unique hasSum_zero
  linear_combination he

/-- The ordinary hypergeometric function is a genuine analytic solution on
its open unit disk whenever the denominator parameter avoids its poles. -/
theorem ordinaryHypergeometric_equation (a b c : ℂ)
    (hc : ∀ n : ℕ,c ≠ -(n : ℂ)) {z : ℂ} (hz : ‖z‖<1) :
    let f := (ordinaryHypergeometric a b c : ℂ → ℂ)
    z*(1-z)*deriv (deriv f) z+(c-(a+b+1)*z)*deriv f z-a*b*f z=0 := by
  apply scalarSeries_second_order_equation _ _ 1 (ordinaryHypergeometric_hasSeries a b c) a b c
  · intro n
    simpa [ordinaryHypergeometricSeries] using ordinaryHypergeometric_coefficient_recurrence a b c hc n
  · exact ENNReal.coe_lt_coe.mpr (by exact_mod_cast hz)

end Inflation.Modulation

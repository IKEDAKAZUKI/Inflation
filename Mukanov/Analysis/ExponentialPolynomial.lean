import Mukanov.Analysis.CertificatePolynomial
import Mukanov.Analysis.IntegerPolynomial
import Mukanov.Analysis.DyadicInterval

/-! Analytic exponential remainders linked to finite dyadic polynomial data. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
namespace Mukanov

def localExpCoefficients (z : ℚ) : List ℚ :=
  [1,z,z^2/2,z^3/6,z^4/24,
    z^5/120,z^6/720,z^7/5040,z^8/40320,z^9/362880,
    z^10/3628800,z^11/39916800,z^12/479001600,z^13/6227020800,z^14/87178291200,
    z^15/1307674368000,z^16/20922789888000,z^17/355687428096000,z^18/6402373705728000,z^19/121645100408832000,
    z^20/2432902008176640000]

def localExpRemainder (z : ℚ) : ℚ := |z|^21*(22/((Nat.factorial 21:ℚ)*21))

theorem local_exp_polynomial_sum (z : ℚ) (u : ℝ) :
    certificatePolynomial (localExpCoefficients z) u=
      ∑ k ∈ Finset.range 21,((z:ℝ)*u)^k/(k.factorial:ℝ) := by
  simp [localExpCoefficients,certificatePolynomial,Finset.sum_range_succ,Nat.factorial]
  ring

theorem local_exp_polynomial_error (z : ℚ) (hz : |z| ≤ 1) {u : ℝ} (hu : |u| ≤ 1) :
    |Real.exp ((z:ℝ)*u)-certificatePolynomial (localExpCoefficients z) u| ≤
      (localExpRemainder z:ℝ) := by
  have hzu : |(z:ℝ)*u| ≤ |(z:ℝ)| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans_eq (mul_one _)
  have hz' : |(z:ℝ)| ≤ 1 := by exact_mod_cast hz
  have h := Real.exp_bound (hzu.trans hz') (by norm_num : 0<(21:ℕ))
  rw [← local_exp_polynomial_sum] at h
  apply h.trans
  change _ ≤ ((|z|^21*(22/((Nat.factorial 21:ℚ)*21)):ℚ):ℝ)
  push_cast
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hzu 21) (by positivity)

def dyadicScalarCoefficients (bits : ℕ) (p : List ℤ) : List ℚ :=
  p.map (fun a => (a:ℚ)/2^bits)

theorem dyadic_scalar_coefficients_eval (bits : ℕ) (p : List ℤ) (u : ℝ) :
    certificatePolynomial (dyadicScalarCoefficients bits p) u=
      integerPolynomial p u/(2:ℝ)^bits := by
  induction p with
  | nil => simp [dyadicScalarCoefficients,certificatePolynomial,integerPolynomial]
  | cons a p ih =>
    simp only [dyadicScalarCoefficients,List.map_cons,certificatePolynomial,integerPolynomial]
    change (((a:ℚ)/2^bits:ℚ):ℝ)+u*certificatePolynomial (dyadicScalarCoefficients bits p) u=_
    rw [ih]
    push_cast
    ring

def expPolynomialDifference (bits : ℕ) (p : List ℤ) (anchor z : ℚ) : List ℚ :=
  certificatePolyAdd (dyadicScalarCoefficients bits p)
    (certificatePolyScale (-anchor) (localExpCoefficients z))

theorem exp_polynomial_difference_eval (bits : ℕ) (p : List ℤ) (anchor z : ℚ) (u : ℝ) :
    certificatePolynomial (expPolynomialDifference bits p anchor z) u=
      integerPolynomial p u/(2:ℝ)^bits-(anchor:ℝ)*certificatePolynomial (localExpCoefficients z) u := by
  rw [expPolynomialDifference,certificate_polynomial_add,dyadic_scalar_coefficients_eval,
    certificate_polynomial_scale]
  push_cast
  ring

def expPolynomialError (bits : ℕ) (p : List ℤ) (I : DyadicInterval) (z : ℚ) : ℚ :=
  I.hi*localExpRemainder z+((I.hi-I.lo)/2)*certificatePolyBound (localExpCoefficients z)+
    certificatePolyBound (expPolynomialDifference bits p ((I.lo+I.hi)/2) z)

theorem exponential_polynomial_enclosure (bits : ℕ) (p : List ℤ) (I : DyadicInterval)
    (a : ℝ) (z : ℚ) (hI : I.Contains (Real.exp a)) (hz : |z| ≤ 1)
    {u : ℝ} (hu : |u| ≤ 1) :
    |Real.exp (a+(z:ℝ)*u)-integerPolynomial p u/(2:ℝ)^bits| ≤
      (expPolynomialError bits p I z:ℝ) := by
  let T := certificatePolynomial (localExpCoefficients z) u
  let v : ℝ := ((I.lo+I.hi)/2:ℚ)
  let e : ℝ := ((I.hi-I.lo)/2:ℚ)
  have he : |Real.exp a-v| ≤ e := by
    dsimp [v,e]
    push_cast
    exact abs_le.mpr ⟨by linarith [hI.1,hI.2],by linarith [hI.1,hI.2]⟩
  have hH : |Real.exp a| ≤ (I.hi:ℝ) := by rw [abs_of_pos (Real.exp_pos a)]; exact hI.2
  have hT : |T| ≤ (certificatePolyBound (localExpCoefficients z):ℝ) := certificate_polynomial_bound _ hu
  have hd : |v*T-integerPolynomial p u/(2:ℝ)^bits| ≤
      (certificatePolyBound (expPolynomialDifference bits p ((I.lo+I.hi)/2) z):ℝ) := by
    have h := certificate_polynomial_bound (expPolynomialDifference bits p ((I.lo+I.hi)/2) z) hu
    rw [exp_polynomial_difference_eval,abs_sub_comm] at h
    exact h
  have ht := local_exp_polynomial_error z hz hu
  have hid : Real.exp (a+(z:ℝ)*u)-integerPolynomial p u/(2:ℝ)^bits=
      Real.exp a*(Real.exp ((z:ℝ)*u)-T)+(Real.exp a-v)*T+
        (v*T-integerPolynomial p u/(2:ℝ)^bits) := by rw [Real.exp_add]; ring
  rw [hid]
  calc
    _ ≤ |Real.exp a*(Real.exp ((z:ℝ)*u)-T)+(Real.exp a-v)*T|+
      |v*T-integerPolynomial p u/(2:ℝ)^bits| := abs_add_le _ _
    _ ≤ (|Real.exp a| * |Real.exp ((z:ℝ)*u)-T|+|Real.exp a-v| * |T|)+
      |v*T-integerPolynomial p u/(2:ℝ)^bits| := by
      exact add_le_add (by simpa only [abs_mul] using abs_add_le (Real.exp a*(Real.exp ((z:ℝ)*u)-T)) ((Real.exp a-v)*T)) le_rfl
    _ ≤ ((I.hi:ℝ)*(localExpRemainder z:ℝ)+e*(certificatePolyBound (localExpCoefficients z):ℝ))+
      (certificatePolyBound (expPolynomialDifference bits p ((I.lo+I.hi)/2) z):ℝ) := by
      apply add_le_add _ hd
      apply add_le_add
      · exact mul_le_mul hH ht (abs_nonneg _) ((abs_nonneg _).trans hH)
      · exact mul_le_mul he hT (abs_nonneg _) ((abs_nonneg _).trans he)
    _ = _ := by simp only [expPolynomialError,v,e,Rat.cast_add,Rat.cast_mul]

theorem rational_exponential_polynomial_enclosure (bits steps : ℕ) (p : List ℤ)
    (a z tol : ℚ) (ha : |a/2^steps| ≤ 1) (hz : |z| ≤ 1)
    (hnum : expPolynomialError bits p (rationalExpInterval 160 steps a) z ≤ tol)
    {u : ℝ} (hu : |u| ≤ 1) :
    |Real.exp ((a:ℝ)+(z:ℝ)*u)-integerPolynomial p u/(2:ℝ)^bits| ≤ (tol:ℝ) := by
  exact (exponential_polynomial_enclosure bits p _ (a:ℝ) z
    (rational_exp_interval_sound 160 steps a ha) hz hu).trans (by exact_mod_cast hnum)

end Mukanov

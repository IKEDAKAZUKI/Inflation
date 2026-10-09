import Mukanov.Bosonic.FockPhases
import Mathlib.Analysis.RCLike.Sqrt

/-! Pointwise phase factorization of a one-mode Bogoliubov pair. This gives
rotation-squeezing-rotation without choosing eigenvector or angle branches.
The zero anomalous coefficient is handled separately by the implementer. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Mukanov.Bosonic

def bogoliubovFirstPhase (u v : ℂ) : ℂ :=
  Complex.sqrt (-u*star v / ((‖u‖:ℂ)*(‖v‖:ℂ)))

def bogoliubovSecondPhase (u v : ℂ) : ℂ :=
  u / ((‖u‖:ℂ)*bogoliubovFirstPhase u v)

lemma bogoliubov_normal_bounds (u v : ℂ) (h : ‖u‖^2-‖v‖^2=1) :
    1 ≤ ‖u‖ ∧ 0 < ‖u‖ := by
  have hu := norm_nonneg u
  have hv := norm_nonneg v
  constructor <;> nlinarith

lemma bogoliubov_first_square (u v : ℂ) :
    (bogoliubovFirstPhase u v)^2 = -u*star v / ((‖u‖:ℂ)*(‖v‖:ℂ)) :=
by
  unfold bogoliubovFirstPhase Complex.sqrt
  exact Complex.cpow_nat_inv_pow _ (by decide : (2:ℕ) ≠ 0)

lemma bogoliubov_first_norm (u v : ℂ) (h : ‖u‖^2-‖v‖^2=1) (hv : v ≠ 0) :
    ‖bogoliubovFirstPhase u v‖ = 1 := by
  have hc := (bogoliubov_normal_bounds u v h).2
  have hs := norm_pos_iff.mpr hv
  have hz : ‖-u*star v / ((‖u‖:ℂ)*(‖v‖:ℂ))‖ = 1 := by
    simp [norm_div, norm_mul, hc.ne', hs.ne']
  have hp : ‖bogoliubovFirstPhase u v‖^2 = 1 := by
    rw [← norm_pow, bogoliubov_first_square, hz]
  nlinarith [norm_nonneg (bogoliubovFirstPhase u v)]

lemma bogoliubov_second_norm (u v : ℂ) (h : ‖u‖^2-‖v‖^2=1) (hv : v ≠ 0) :
    ‖bogoliubovSecondPhase u v‖ = 1 := by
  have hc := (bogoliubov_normal_bounds u v h).2
  simp [bogoliubovSecondPhase, norm_div, norm_mul, bogoliubov_first_norm u v h hv, hc.ne']

/-- Exact finite coefficient equations for the two constructed unit phases. -/
theorem bogoliubov_phase_coefficients (u v : ℂ) (h : ‖u‖^2-‖v‖^2=1) (hv : v ≠ 0) :
    let p := bogoliubovFirstPhase u v
    let q := bogoliubovSecondPhase u v
    (‖u‖:ℂ)*q*p = u ∧ -(‖v‖:ℂ)*q*star p = v := by
  dsimp only
  let p := bogoliubovFirstPhase u v
  have hpnorm : ‖p‖=1 := bogoliubov_first_norm u v h hv
  have hp : p ≠ 0 := norm_ne_zero_iff.mp (by rw [hpnorm]; norm_num)
  have hpn : star p*p=1 := unit_modulus_star_mul hpnorm
  have hc : (‖u‖:ℂ) ≠ 0 := by exact_mod_cast (bogoliubov_normal_bounds u v h).2.ne'
  have hs : (‖v‖:ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hv).ne'
  have hps : p^2 * ((‖u‖:ℂ)*(‖v‖:ℂ)) = -u*star v :=
    (eq_div_iff (mul_ne_zero hc hs)).mp (bogoliubov_first_square u v)
  have hvv : star v*v = (‖v‖:ℂ)^2 := by simp [Complex.star_def, RCLike.conj_mul]
  have hrel : (‖u‖:ℂ)*p^2*v = -(‖v‖:ℂ)*u := by
    apply mul_right_cancel₀ hs
    calc
      ((‖u‖:ℂ)*p^2*v)*(‖v‖:ℂ) = (p^2*((‖u‖:ℂ)*(‖v‖:ℂ)))*v := by ring
      _ = (-u*star v)*v := by rw [hps]
      _ = (-(‖v‖:ℂ)*u)*(‖v‖:ℂ) := by linear_combination -u*hvv
  constructor
  · change (‖u‖:ℂ)*(u/((‖u‖:ℂ)*p))*p = u
    calc
      _ = (u/((‖u‖:ℂ)*p))*((‖u‖:ℂ)*p) := by ring
      _ = u := div_mul_cancel₀ u (mul_ne_zero hc hp)
  · change -(‖v‖:ℂ)*(u/((‖u‖:ℂ)*p))*star p = v
    rw [show -(‖v‖:ℂ)*(u/((‖u‖:ℂ)*p))*star p =
      (-(‖v‖:ℂ)*u*star p)/((‖u‖:ℂ)*p) by ring]
    apply (div_eq_iff (mul_ne_zero hc hp)).mpr
    linear_combination -star p*hrel + ((‖u‖:ℂ)*p*v)*hpn

end Mukanov.Bosonic

import Mukanov.Bosonic.TMSVCharacteristic

/-! Exact two-mode Bogoliubov algebra for the original displacement convention.
These are finite algebra identities used by the subsequent actual Hilbert
unitary construction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic

/-- The real-quadratic norm polynomial in complex amplitude coordinates. -/
def amplitudeSquare (p : ℂ × ℂ) : ℂ := star p.1 * p.1 + star p.2 * p.2

/-- The exponent of the joint displacement cocycle. -/
def amplitudePhase (p q : ℂ × ℂ) : ℂ :=
  (p.1 * star q.1 - star p.1 * q.1 + p.2 * star q.2 - star p.2 * q.2) / 2

/-- The two-mode squeezing amplitude map with real coefficients. -/
def squeezingAmplitude (c lam : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  ((c : ℂ) * (p.1 + (lam : ℂ) * star p.2),
    (c : ℂ) * (p.2 + (lam : ℂ) * star p.1))

lemma squeezing_amplitude_add (c lam : ℝ) (p q : ℂ × ℂ) :
    squeezingAmplitude c lam (p + q) = squeezingAmplitude c lam p + squeezingAmplitude c lam q := by
  ext <;> simp [squeezingAmplitude, star_add] <;> ring

lemma squeezing_amplitude_sub (c lam : ℝ) (p q : ℂ × ℂ) :
    squeezingAmplitude c lam (p - q) = squeezingAmplitude c lam p - squeezingAmplitude c lam q := by
  ext <;> simp [squeezingAmplitude, star_sub] <;> ring

@[simp] lemma squeezing_amplitude_zero (c lam : ℝ) : squeezingAmplitude c lam 0 = 0 := by
  simp [squeezingAmplitude]

lemma squeezing_amplitude_neg (c lam : ℝ) (p : ℂ × ℂ) :
    squeezingAmplitude c lam (-p) = -squeezingAmplitude c lam p := by
  ext <;> simp [squeezingAmplitude] <;> ring

lemma squeezing_amplitude_inverse (c lam : ℝ)
    (hc : (c : ℂ) ^ 2 * (1 - (lam : ℂ) ^ 2) = 1) (p : ℂ × ℂ) :
    squeezingAmplitude c (-lam) (squeezingAmplitude c lam p) = p := by
  ext
  · change (c : ℂ) * ((c : ℂ) * (p.1 + (lam : ℂ) * star p.2) +
      ((-lam : ℝ) : ℂ) * star ((c : ℂ) * (p.2 + (lam : ℂ) * star p.1))) = p.1
    simp only [Complex.ofReal_neg, star_mul, star_add, star_star,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    calc
      _ = ((c : ℂ) ^ 2 * (1 - (lam : ℂ) ^ 2)) * p.1 := by ring
      _ = _ := by rw [hc, one_mul]
  · change (c : ℂ) * ((c : ℂ) * (p.2 + (lam : ℂ) * star p.1) +
      ((-lam : ℝ) : ℂ) * star ((c : ℂ) * (p.1 + (lam : ℂ) * star p.2))) = p.2
    simp only [Complex.ofReal_neg, star_mul, star_add, star_star,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    calc
      _ = ((c : ℂ) ^ 2 * (1 - (lam : ℂ) ^ 2)) * p.2 := by ring
      _ = _ := by rw [hc, one_mul]

lemma squeezing_amplitude_inverse_right (c lam : ℝ)
    (hc : (c : ℂ) ^ 2 * (1 - (lam : ℂ) ^ 2) = 1) (p : ℂ × ℂ) :
    squeezingAmplitude c lam (squeezingAmplitude c (-lam) p) = p := by
  have hc' : (c : ℂ) ^ 2 * (1 - ((-lam : ℝ) : ℂ) ^ 2) = 1 := by simpa using hc
  simpa using squeezing_amplitude_inverse c (-lam) hc' p

lemma squeezing_amplitude_surjective (c lam : ℝ)
    (hc : (c : ℂ) ^ 2 * (1 - (lam : ℂ) ^ 2) = 1) :
    Function.Surjective (squeezingAmplitude c lam) := by
  intro p
  exact ⟨squeezingAmplitude c (-lam) p, squeezing_amplitude_inverse_right c lam hc p⟩

lemma squeezing_phase_polynomial (c lam : ℝ) (p q : ℂ × ℂ) :
    amplitudePhase (squeezingAmplitude c lam p) (squeezingAmplitude c lam q) =
      ((c : ℂ) ^ 2 * (1 - (lam : ℂ) ^ 2)) * amplitudePhase p q := by
  simp only [amplitudePhase, squeezingAmplitude, Prod.fst, Prod.snd,
    star_mul, star_add, star_star, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  ring

lemma squeezing_phase_preserved (c lam : ℝ)
    (hc : (c : ℂ) ^ 2 * (1 - (lam : ℂ) ^ 2) = 1) (p q : ℂ × ℂ) :
    amplitudePhase (squeezingAmplitude c lam p) (squeezingAmplitude c lam q) =
      amplitudePhase p q := by rw [squeezing_phase_polynomial, hc, one_mul]

lemma squeezing_quadratic_polynomial (c lam : ℝ) (p : ℂ × ℂ) :
    -(1 + (lam : ℂ) ^ 2) * amplitudeSquare (squeezingAmplitude c lam p) +
      2 * (lam : ℂ) *
        ((squeezingAmplitude c lam p).1 * (squeezingAmplitude c lam p).2 +
          star (squeezingAmplitude c lam p).1 * star (squeezingAmplitude c lam p).2) =
      -(c : ℂ) ^ 2 * (1 - (lam : ℂ) ^ 2) ^ 2 * amplitudeSquare p := by
  simp only [amplitudeSquare, squeezingAmplitude, Prod.fst, Prod.snd,
    star_mul, star_add, star_star, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  ring

/-- The derived TMSV characteristic becomes the vacuum characteristic under B. -/
lemma squeezing_tmsv_exponent (c lam : ℝ)
    (hc : (c : ℂ) ^ 2 * (1 - (lam : ℂ) ^ 2) = 1)
    (hw : 1 - (lam : ℂ) ^ 2 ≠ 0) (p : ℂ × ℂ) :
    tmsvDisplacementExponent lam (squeezingAmplitude c lam p).1
        (squeezingAmplitude c lam p).2 = -amplitudeSquare p / 2 := by
  calc
    _ = (-(1 + (lam : ℂ) ^ 2) * amplitudeSquare (squeezingAmplitude c lam p) +
        2 * (lam : ℂ) *
          ((squeezingAmplitude c lam p).1 * (squeezingAmplitude c lam p).2 +
            star (squeezingAmplitude c lam p).1 * star (squeezingAmplitude c lam p).2)) /
          (2 * (1 - (lam : ℂ) ^ 2)) := by
      simp only [tmsvDisplacementExponent, amplitudeSquare]
      field_simp <;> ring
    _ = -(c : ℂ) ^ 2 * (1 - (lam : ℂ) ^ 2) ^ 2 * amplitudeSquare p /
        (2 * (1 - (lam : ℂ) ^ 2)) := by rw [squeezing_quadratic_polynomial]
    _ = -((c : ℂ) ^ 2 * (1 - (lam : ℂ) ^ 2)) * amplitudeSquare p / 2 := by
      field_simp <;> ring
    _ = _ := by rw [hc]; ring

/-- The actual normalization coefficient, finite for every 0 <= lambda < 1. -/
def squeezingScale (lam : ℝ) : ℝ := (Real.sqrt (1 - lam ^ 2))⁻¹

lemma squeezing_scale_identity (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) :
    (squeezingScale lam : ℂ) ^ 2 * (1 - (lam : ℂ) ^ 2) = 1 := by
  have hw := tmsv_gaussian_width_pos lam h0 h1
  have hs : (Real.sqrt (1 - lam ^ 2)) ^ 2 = 1 - lam ^ 2 := Real.sq_sqrt hw.le
  have hn : Real.sqrt (1 - lam ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
  have hh : (squeezingScale lam) ^ 2 * (1 - lam ^ 2) = 1 := by
    rw [squeezingScale, inv_pow, hs, inv_mul_cancel₀ hw.ne']
  exact_mod_cast hh

end Mukanov.Bosonic

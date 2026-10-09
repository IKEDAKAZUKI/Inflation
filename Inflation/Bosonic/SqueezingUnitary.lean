import Inflation.Bosonic.JointDisplacement

section


/-! Exact two-mode Bogoliubov algebra for the original displacement convention.
These are finite algebra identities used by the subsequent actual Hilbert
unitary construction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic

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

end Inflation.Bosonic

end

end

section


/-! An actual two-mode squeezing unitary on the original coefficient Fock space.
Its coherent Gram law follows from the evaluated TMSV characteristic. Totality
follows from actual joint Weyl injectivity. No implementing-unitary hypothesis
is used in this construction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace

/-- The scalar relating exponential vectors to displaced vacuum vectors. -/
def coherentWeight (p : ℂ × ℂ) : ℂ := Complex.exp (amplitudeSquare p / 2)

/-- A family of displaced copies of the ORIGINAL normalized TMSV vector. -/
def squeezedCoherent (lam : ℝ) (p : ℂ × ℂ) : FockSpace (ℕ × ℕ) :=
  coherentWeight p •
    jointDisplacement (squeezingAmplitude (squeezingScale lam) lam p).1
      (squeezingAmplitude (squeezingScale lam) lam p).2
        (schmidtVector (tmsvCoefficient lam))

lemma joint_displacement_phase_eq (p q : ℂ × ℂ) :
    displacementPhase p.1 q.1 * displacementPhase p.2 q.2 =
      Complex.exp (amplitudePhase p q) := by
  rw [displacementPhase, displacementPhase, ← Complex.exp_add]
  congr 1
  simp only [amplitudePhase]
  ring

lemma coherent_weight_gram_identity (p q : ℂ × ℂ) :
    star (coherentWeight p) * coherentWeight q *
      (Complex.exp (amplitudePhase (-p) q) * Complex.exp (-amplitudeSquare (q - p) / 2)) =
      Complex.exp (star p.1 * q.1 + star p.2 * q.2) := by
  have hstar : star (coherentWeight p) = coherentWeight p := by
    unfold coherentWeight
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [amplitudeSquare, map_div₀, map_add, map_mul, map_ofNat,
      Complex.star_def, Complex.conj_conj]
    ring
  rw [hstar]
  simp only [coherentWeight, ← Complex.exp_add]
  congr 1
  simp only [amplitudeSquare, amplitudePhase, Prod.fst_neg, Prod.snd_neg,
    Prod.fst_sub, Prod.snd_sub, star_sub, star_neg]
  ring

/-- This kernel equality is proved for the constructed target vectors. -/
theorem squeezed_coherent_gram (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1)
    (p q : ℂ × ℂ) :
    inner ℂ (squeezedCoherent lam p) (squeezedCoherent lam q) =
      inner ℂ (jointExponential p) (jointExponential q) := by
  have hc := squeezing_scale_identity lam h0 h1
  have hw : 1 - (lam : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (tmsv_gaussian_width_pos lam h0 h1).ne'
  simp only [squeezedCoherent, inner_smul_left, inner_smul_right]
  rw [joint_displacement_cross_inner,
    tmsv_joint_displacement_expectation lam h0 h1]
  have hsub := squeezing_amplitude_sub (squeezingScale lam) lam q p
  have hneg := squeezing_amplitude_neg (squeezingScale lam) lam p
  have he : tmsvDisplacementExponent lam
      ((squeezingAmplitude (squeezingScale lam) lam q).1 -
        (squeezingAmplitude (squeezingScale lam) lam p).1)
      ((squeezingAmplitude (squeezingScale lam) lam q).2 -
        (squeezingAmplitude (squeezingScale lam) lam p).2) =
      -amplitudeSquare (q - p) / 2 := by
    simpa only [squeezing_amplitude_sub, Prod.fst_sub, Prod.snd_sub] using
      squeezing_tmsv_exponent (squeezingScale lam) lam hc hw (q - p)

  have hp : displacementPhase (-(squeezingAmplitude (squeezingScale lam) lam p).1)
        (squeezingAmplitude (squeezingScale lam) lam q).1 *
      displacementPhase (-(squeezingAmplitude (squeezingScale lam) lam p).2)
        (squeezingAmplitude (squeezingScale lam) lam q).2 =
      Complex.exp (amplitudePhase (-p) q) := by
    have hh := joint_displacement_phase_eq
      (-(squeezingAmplitude (squeezingScale lam) lam p))
      (squeezingAmplitude (squeezingScale lam) lam q)
    simp only [Prod.fst_neg, Prod.snd_neg] at hh
    rw [hh, ← hneg, squeezing_phase_preserved _ _ hc]
  rw [he, hp, joint_exponential_inner]
  simpa only [Complex.star_def, mul_assoc, mul_left_comm, mul_comm] using coherent_weight_gram_identity p q

/-- Target totality is derived from the nonzero TMSV vector and the inverse B map. -/
theorem squeezed_coherent_total (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) :
    (Submodule.span ℂ (Set.range (squeezedCoherent lam))).topologicalClosure = ⊤ := by
  let psi := schmidtVector (tmsvCoefficient lam)
  have hn : psi ≠ 0 := by
    have hh := (tmsv_state_normalized h0 h1).1
    intro hz
    simp only [psi, hz, norm_zero] at hh
    norm_num at hh
  have hc := squeezing_scale_identity lam h0 h1
  have hspan : Submodule.span ℂ (Set.range (fun p : ℂ × ℂ =>
      jointDisplacement p.1 p.2 psi)) ≤
        Submodule.span ℂ (Set.range (squeezedCoherent lam)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p, rfl⟩
    obtain ⟨q, hq⟩ := squeezing_amplitude_surjective (squeezingScale lam) lam hc p
    have hmem := (Submodule.span ℂ (Set.range (squeezedCoherent lam))).smul_mem
      ((coherentWeight q)⁻¹) (Submodule.subset_span (Set.mem_range_self q))
    have hnq : coherentWeight q ≠ 0 := Complex.exp_ne_zero _
    have he : (coherentWeight q)⁻¹ • squeezedCoherent lam q =
        jointDisplacement p.1 p.2 psi := by
      rw [squeezedCoherent, smul_smul, inv_mul_cancel₀ hnq, one_smul, hq]
    rw [he] at hmem
    exact hmem
  have hh := Submodule.topologicalClosure_mono hspan
  rw [joint_displacement_orbit_total psi hn] at hh
  exact eq_top_iff.mpr hh

/-- A constructed unitary, with no Gaussian realization supplied as an input. -/
def twoModeSqueezing (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) :
    FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ) :=
  coherentFamilyUnitary (squeezedCoherent lam) (squeezed_coherent_gram lam h0 h1)
    (squeezed_coherent_total lam h0 h1)

@[simp] theorem two_mode_squeezing_exponential (lam : ℝ)
    (h0 : 0 ≤ lam) (h1 : lam < 1) (p : ℂ × ℂ) :
    twoModeSqueezing lam h0 h1 (jointExponential p) = squeezedCoherent lam p :=
  coherent_family_unitary_exponential _ _ _ _

/-- The unitary prepares exactly the original source vector, including lambda=0. -/
theorem two_mode_squeezing_vacuum (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1) :
    twoModeSqueezing lam h0 h1 (ket (0, 0)) = schmidtVector (tmsvCoefficient lam) := by
  have h := two_mode_squeezing_exponential lam h0 h1 (0, 0)
  simpa [jointExponential, squeezedCoherent, coherentWeight, amplitudeSquare,
    squeezingAmplitude, fock_product_kets] using h

end Inflation.Bosonic

end

end

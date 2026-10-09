import Mukanov.Bosonic.JointDisplacement
import Mukanov.Bosonic.SqueezingAlgebra

/-! An actual two-mode squeezing unitary on the original coefficient Fock space.
Its coherent Gram law follows from the evaluated TMSV characteristic. Totality
follows from actual joint Weyl injectivity. No implementing-unitary hypothesis
is used in this construction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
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

end Mukanov.Bosonic

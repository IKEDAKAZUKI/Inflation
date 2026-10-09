import Inflation.Bosonic.JointDisplacement

/-! Actual passive Fock unitaries constructed from the original exponential
vectors. The input to the construction is finite-dimensional amplitude algebra.
No Hilbert-space implementer or operator Weyl law is an assumption. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open InnerProductSpace

def pairHermitian (p q : ℂ × ℂ) : ℂ := star p.1*q.1 + star p.2*q.2

/-- Second quantization on the original two-mode Fock coefficient space. -/
def passivePairUnitary (F : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
    (hF : ∀ p q, pairHermitian (F p) (F q) = pairHermitian p q) :
    FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ) :=
  coherentFamilyUnitary (fun p => jointExponential (F p))
    (by intro p q; simpa only [joint_exponential_inner, pairHermitian] using congrArg Complex.exp (hF p q))
    (by
      have hr : Set.range (fun p => jointExponential (F p)) = Set.range jointExponential := by
        ext x
        constructor
        · rintro ⟨p,rfl⟩; exact ⟨F p,rfl⟩
        · rintro ⟨p,rfl⟩; exact ⟨F.symm p,by simp only [F.apply_symm_apply]⟩
      rw [hr]
      exact joint_exponential_total)

@[simp] theorem passive_pair_exponential (F : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
    (hF : ∀ p q, pairHermitian (F p) (F q) = pairHermitian p q) (p : ℂ × ℂ) :
    passivePairUnitary F hF (jointExponential p) = jointExponential (F p) :=
  coherent_family_unitary_exponential _ _ _ p

lemma passive_pair_multiplier (F : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
    (hF : ∀ p q, pairHermitian (F p) (F q) = pairHermitian p q) (a p : ℂ × ℂ) :
    displacementMultiplier (F a).1 (F p).1 * displacementMultiplier (F a).2 (F p).2 =
      displacementMultiplier a.1 p.1 * displacementMultiplier a.2 p.2 := by
  simp only [displacementMultiplier, ← Complex.exp_add]
  congr 1
  have h1 := hF a a
  have h2 := hF a p
  unfold pairHermitian at h1 h2
  linear_combination -h1/2 - h2

/-- Bounded intertwining on every Fock vector, proved by exponential totality. -/
theorem passive_pair_displacement (F : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
    (hF : ∀ p q, pairHermitian (F p) (F q) = pairHermitian p q)
    (a : ℂ × ℂ) (x : FockSpace (ℕ × ℕ)) :
    jointDisplacement (F a).1 (F a).2 (passivePairUnitary F hF x) =
      passivePairUnitary F hF (jointDisplacement a.1 a.2 x) := by
  let U := (passivePairUnitary F hF).toLinearIsometry.toContinuousLinearMap
  have he : (jointDisplacement (F a).1 (F a).2).comp U =
      U.comp (jointDisplacement a.1 a.2) := by
    apply joint_operator_ext_exponential
    intro p
    change jointDisplacement (F a).1 (F a).2 (passivePairUnitary F hF (jointExponential p)) =
      passivePairUnitary F hF (jointDisplacement a.1 a.2 (jointExponential p))
    rw [passive_pair_exponential, joint_displacement_exponential,
      joint_displacement_exponential, map_smul, passive_pair_exponential,
      passive_pair_multiplier F hF a p]
    congr 1
    change jointExponential (F p + F a) = jointExponential (F (p+a))
    rw [map_add]
  exact congrArg (fun A : FockOperator (ℕ × ℕ) => A x) he

def pairMix (c s : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  ((c : ℂ)*p.1+(s : ℂ)*p.2, -(s : ℂ)*p.1+(c : ℂ)*p.2)

lemma pair_mix_inverse (c s : ℝ) (h : c^2+s^2=1) (p : ℂ × ℂ) :
    pairMix c (-s) (pairMix c s p) = p := by
  have hc : (c : ℂ)^2+(s : ℂ)^2=1 := by exact_mod_cast h
  ext <;> simp only [pairMix, Prod.fst, Prod.snd, Complex.ofReal_neg] <;>
    [linear_combination p.1*hc; linear_combination p.2*hc]

def pairMixEquiv (c s : ℝ) (h : c^2+s^2=1) : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ) where
  toFun := pairMix c s
  invFun := pairMix c (-s)
  left_inv := pair_mix_inverse c s h
  right_inv := by
    intro p
    simpa using pair_mix_inverse c (-s) (by nlinarith) p
  map_add' := by intro p q; ext <;> simp [pairMix] <;> ring
  map_smul' := by intro z p; ext <;> simp [pairMix] <;> ring

lemma pair_mix_hermitian (c s : ℝ) (h : c^2+s^2=1) (p q : ℂ × ℂ) :
    pairHermitian (pairMixEquiv c s h p) (pairMixEquiv c s h q) = pairHermitian p q := by
  have hc : (c : ℂ)^2+(s : ℂ)^2=1 := by exact_mod_cast h
  change pairHermitian (pairMix c s p) (pairMix c s q) = _
  simp only [pairHermitian, pairMix, Prod.fst, Prod.snd, star_add, star_mul, star_neg,
    Complex.star_def, Complex.conj_ofReal]
  linear_combination (starRingEnd ℂ p.1*q.1+starRingEnd ℂ p.2*q.2)*hc

def passiveMix (c s : ℝ) (h : c^2+s^2=1) :
    FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ) :=
  passivePairUnitary (pairMixEquiv c s h) (pair_mix_hermitian c s h)

end Inflation.Bosonic

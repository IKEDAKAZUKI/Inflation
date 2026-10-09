import Inflation.Bosonic.FiniteEnergyConverse
import Inflation.Bosonic.HilbertSchmidtGram

/-! Second-moment energy domains from an actual rectangular purification
factor. Factorization and first-quadrature graph images are explicit. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

def annihilationProbe (s : Fin 2) (p : ℕ × ℕ) : FockSpace (ℕ × ℕ) :=
  (Real.sqrt ((fockOccupation s p : ℝ) + 1) : ℂ) • ket (fockRaise s p)

def creationProbe (s : Fin 2) (p : ℕ × ℕ) : FockSpace (ℕ × ℕ) :=
  if fockOccupation s p = 0 then 0
  else (Real.sqrt (fockOccupation s p : ℝ) : ℂ) • ket (fockLower s p)

def quadratureProbe (i : Fin 2 × Fin 2) (p : ℕ × ℕ) : FockSpace (ℕ × ℕ) :=
  if i.2 = 0 then ((Real.sqrt 2 / 2 : ℝ) : ℂ) •
    (annihilationProbe i.1 p + creationProbe i.1 p)
  else (-Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) •
    (creationProbe i.1 p - annihilationProbe i.1 p)

lemma annihilation_probe_pairing (s : Fin 2) (p : ℕ × ℕ)
    (x : FockSpace (ℕ × ℕ)) :
    inner ℂ (annihilationProbe s p) x = annihilationCoefficient s x p := by
  simp only [annihilationProbe, inner_smul_left, Complex.conj_ofReal,
    ket_inner, annihilation_coefficient_index]

lemma creation_probe_pairing (s : Fin 2) (p : ℕ × ℕ)
    (x : FockSpace (ℕ × ℕ)) :
    inner ℂ (creationProbe s p) x = creationCoefficient s x p := by
  unfold creationProbe
  split_ifs <;> simp only [inner_zero_left, inner_smul_left,
    Complex.conj_ofReal, ket_inner, creation_coefficient_index, *, ite_true, ite_false]

/-- The original unbounded coefficient functional has a finite-support probe. -/
lemma quadrature_probe_pairing (i : Fin 2 × Fin 2) (p : ℕ × ℕ)
    (x : FockSpace (ℕ × ℕ)) :
    inner ℂ (quadratureProbe i p) x = quadratureCoefficient i x p := by
  unfold quadratureProbe quadratureCoefficient
  split_ifs <;> simp only [inner_smul_left, inner_add_left, inner_sub_left,
    map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg,
    annihilation_probe_pairing, creation_probe_pairing]

lemma factor_adjoint_row_square {κ : Type*}
    (rho : FockOperator (ℕ × ℕ)) (T : FockSpace κ →L[ℂ] FockSpace (ℕ × ℕ))
    (hfactor : rho = T.comp T.adjoint) (p : ℕ × ℕ) :
    ‖T.adjoint (ket p)‖ ^ 2 = fockDiagonal rho p := by
  calc
    _ = (inner ℂ (T.adjoint (ket p)) (T.adjoint (ket p))).re := by
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) (T.adjoint (ket p))).symm
    _ = _ := by rw [ContinuousLinearMap.adjoint_inner_left, hfactor]; rfl

lemma factor_creation_adjoint_row {κ : Type*}
    (T B : FockSpace κ →L[ℂ] FockSpace (ℕ × ℕ)) (s : Fin 2)
    (hdom : ∀ k, HasCreationImage s (T (ket k)) (B (ket k))) (p : ℕ × ℕ) :
    B.adjoint (ket p) = T.adjoint (creationProbe s p) := by
  apply fock_vector_ext_inner_ket
  intro k
  rw [ContinuousLinearMap.adjoint_inner_left, ket_inner,
    ContinuousLinearMap.adjoint_inner_left, creation_probe_pairing, hdom k p]

lemma factor_quadrature_adjoint_row {κ : Type*}
    (T B : FockSpace κ →L[ℂ] FockSpace (ℕ × ℕ)) (i : Fin 2 × Fin 2)
    (hdom : ∀ k, HasQuadratureImage i (T (ket k)) (B (ket k))) (p : ℕ × ℕ) :
    B.adjoint (ket p) = T.adjoint (quadratureProbe i p) := by
  apply fock_vector_ext_inner_ket
  intro k
  rw [ContinuousLinearMap.adjoint_inner_left, ket_inner,
    ContinuousLinearMap.adjoint_inner_left, quadrature_probe_pairing, hdom k p]

lemma factor_creation_raised_row_square {κ : Type*}
    (rho : FockOperator (ℕ × ℕ)) (T B : FockSpace κ →L[ℂ] FockSpace (ℕ × ℕ))
    (hfactor : rho = T.comp T.adjoint) (s : Fin 2)
    (hdom : ∀ k, HasCreationImage s (T (ket k)) (B (ket k))) (p : ℕ × ℕ) :
    ‖B.adjoint (ket (fockRaise s p))‖ ^ 2 =
      ((fockOccupation s p : ℝ) + 1) * fockDiagonal rho p := by
  rw [factor_creation_adjoint_row T B s hdom]
  simp only [creationProbe, fock_occupation_raise, Nat.add_eq_zero_iff,
    one_ne_zero, and_false, if_false, fock_lower_raise, Nat.cast_add, Nat.cast_one,
    map_smul, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity : 0 ≤ (fockOccupation s p : ℝ) + 1),
    factor_adjoint_row_square rho T hfactor]

/-- Actual first-quadrature Hilbert--Schmidt images of any purification factor
imply finite spectral energy of that same density. -/
theorem purification_finite_energy {κ : Type*}
    (rho : FockOperator (ℕ × ℕ)) (hp : 0 ≤ rho)
    (T : FockSpace κ →L[ℂ] FockSpace (ℕ × ℕ))
    (hfactor : rho = T.comp T.adjoint)
    (R : (Fin 2 × Fin 2) → FockSpace κ →L[ℂ] FockSpace (ℕ × ℕ))
    (hR : ∀ i, IsFockHilbertSchmidt (R i))
    (hdom : ∀ i k, HasQuadratureImage i (T (ket k)) (R i (ket k))) :
    HasFiniteFockEnergy rho := by
  let B := fun s : Fin 2 => (((Real.sqrt 2 / 2 : ℝ) : ℂ)) •
    (R (s, 0) - Complex.I • R (s, 1))
  have hB : ∀ s, IsFockHilbertSchmidt (B s) := by
    intro s
    exact hs_smul _ _ (hs_sub _ _ (hR (s, 0)) (hs_smul _ _ (hR (s, 1))))
  have hBd : ∀ s k, HasCreationImage s (T (ket k)) (B s (ket k)) := by
    intro s k
    exact creation_image_of_quadrature_pair s (hdom (s, 0) k) (hdom (s, 1) k)
  have hs : ∀ s, Summable (fun p : ℕ × ℕ =>
      ((fockOccupation s p : ℝ) + 1) * fockDiagonal rho p) := by
    intro s
    have h := (hs_adjoint (B s) (hB s)).1.comp_injective (fock_raise_injective s)
    simpa only [Function.comp_def,
      factor_creation_raised_row_square rho T (B s) hfactor s (hBd s)] using h
  apply ((hs 0).add (hs 1)).of_nonneg_of_le
    (fun p => mul_nonneg (fock_energy_weight_nonneg p) (fock_diagonal_nonneg hp p))
  intro p
  have hd := fock_diagonal_nonneg hp p
  simp only [fockEnergyWeight, fockOccupation, ite_true,
    show (1 : Fin 2) ≠ 0 by decide, if_false]
  nlinarith

end Inflation.Bosonic

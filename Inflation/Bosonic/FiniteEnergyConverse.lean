import Inflation.Bosonic.FiniteEnergyCovariance

/-! Finite oscillator energy follows from actual square-root quadrature images.
Only second-moment Hilbert--Schmidt domains are used. No fourth moment or
strong domain for products of unbounded quadratures is required. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

lemma fock_vector_ext_inner_ket {ι : Type*} {x y : FockSpace ι}
    (h : ∀ k, inner ℂ x (ket k) = inner ℂ y (ket k)) : x = y := by
  apply lp.ext
  funext k
  apply star_injective
  simpa only [inner_ket] using h k

lemma creation_sqrt_adjoint_rows (rho : FockOperator (ℕ × ℕ))
    (B : FockOperator (ℕ × ℕ)) (side : Fin 2)
    (hB : ∀ k, HasCreationImage side (CFC.sqrt rho (ket k)) (B (ket k)))
    (p : ℕ × ℕ) : B.adjoint (ket p) = creationSqrtRows rho side p := by
  apply fock_vector_ext_inner_ket
  intro k
  rw [ContinuousLinearMap.adjoint_inner_left, ket_inner, hB k p,
    creation_coefficient_index]
  by_cases hz : fockOccupation side p = 0
  · simp only [if_pos hz, creationSqrtRows, inner_zero_left]
  · simp only [if_neg hz, creationSqrtRows, inner_smul_left,
      Complex.conj_ofReal, density_sqrt_row_pair]

/-- Actual creation images control the positive spectral number sums. -/
theorem finite_energy_of_creation_sqrt_images (rho : FockOperator (ℕ × ℕ))
    (hp : 0 ≤ rho) (B : Fin 2 → FockOperator (ℕ × ℕ))
    (hhs : ∀ s, IsFockHilbertSchmidt (B s))
    (hdom : ∀ s k, HasCreationImage s (CFC.sqrt rho (ket k)) (B s (ket k))) :
    HasFiniteFockEnergy rho := by
  have hs : ∀ s, Summable (fun p : ℕ × ℕ =>
      ((fockOccupation s p : ℝ) + 1) * fockDiagonal rho p) := by
    intro s
    have h := (hs_adjoint (B s) (hhs s)).1.comp_injective (fock_raise_injective s)
    simpa only [Function.comp_def, creation_sqrt_adjoint_rows rho (B s) s (hdom s),
      creation_sqrt_raised_row_square hp] using h
  apply ((hs 0).add (hs 1)).of_nonneg_of_le
    (fun p => mul_nonneg (fock_energy_weight_nonneg p) (fock_diagonal_nonneg hp p))
  intro p
  have hd := fock_diagonal_nonneg hp p
  simp only [fockEnergyWeight, fockOccupation, ite_true,
    show (1 : Fin 2) ≠ 0 by decide, if_false]
  nlinarith

lemma creation_image_of_quadrature_pair (s : Fin 2)
    {psi q p : FockSpace (ℕ × ℕ)}
    (hq : HasQuadratureImage (s, 0) psi q)
    (hp : HasQuadratureImage (s, 1) psi p) :
    HasCreationImage s psi
      (((Real.sqrt 2 / 2 : ℝ) : ℂ) • (q - Complex.I • p)) := by
  have hk : (((Real.sqrt 2 / 2 : ℝ) : ℂ)) ^ 2 = (1 / 2 : ℂ) := by
    have hr : (Real.sqrt (2 : ℝ) / 2) ^ 2 = (1 : ℝ) / 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hc := congrArg (fun x : ℝ => (x : ℂ)) hr
    push_cast at hc
    push_cast
    exact hc
  intro j
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_sub,
    Pi.sub_apply, hq j, hp j, quadratureCoefficient, ite_true,
    show (1 : Fin 2) ≠ 0 by decide, if_false]
  calc
    _ = (2 * (((Real.sqrt 2 / 2 : ℝ) : ℂ)) ^ 2) * creationCoefficient s psi j := by
      ring_nf
      simp only [Complex.I_sq]
      ring
    _ = _ := by rw [hk]; ring

/-- Finite energy is a conclusion from Hilbert--Schmidt images of q and p. -/
theorem finite_energy_of_quadrature_sqrt_images (rho : FockOperator (ℕ × ℕ))
    (hp : 0 ≤ rho) (F : (Fin 2 × Fin 2) → FockOperator (ℕ × ℕ))
    (hhs : ∀ i, IsFockHilbertSchmidt (F i))
    (hdom : ∀ i k, HasQuadratureImage i (CFC.sqrt rho (ket k)) (F i (ket k))) :
    HasFiniteFockEnergy rho := by
  let B := fun s : Fin 2 => (((Real.sqrt 2 / 2 : ℝ) : ℂ)) •
    (F (s, 0) - Complex.I • F (s, 1))
  apply finite_energy_of_creation_sqrt_images rho hp B
  · intro s
    exact hs_smul _ _ (hs_sub _ _ (hhs (s, 0)) (hs_smul _ _ (hhs (s, 1))))
  · intro s k
    exact creation_image_of_quadrature_pair s (hdom (s, 0) k) (hdom (s, 1) k)

/-- The existing intrinsic covariance predicate already enforces finite energy. -/
theorem covariance_implies_finite_energy {rho : FockOperator (ℕ × ℕ)}
    {d : (Fin 2 × Fin 2) → ℝ} {V : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℝ}
    (h : HasFockCovariance rho d V) : HasFiniteFockEnergy rho := by
  obtain ⟨ht, hp, _, F, hF, hdom, _, _⟩ := h
  have hQ : IsFockHilbertSchmidt (CFC.sqrt rho) := by
    simpa only [CFC.abs_of_nonneg rho hp] using (sqrt_abs_hs rho ht).1
  exact finite_energy_of_quadrature_sqrt_images rho hp
    (fun i => F i + (d i : ℂ) • CFC.sqrt rho)
    (fun i => (hs_add _ _ (hF i) (hs_smul _ _ hQ)).1) hdom

/-- Exact equivalence of the spectral energy domain and the original
intrinsic covariance domain, valid for arbitrary mixed densities. -/
theorem finite_energy_iff_covariance (rho : FockDensity (ℕ × ℕ)) :
    HasFiniteFockEnergy rho.operator ↔ ∃ d V, HasFockCovariance rho.operator d V := by
  constructor
  · intro he
    exact ⟨densityQuadratureMean rho he, finiteEnergyCovariance rho he,
      finite_energy_density_covariance rho he⟩
  · rintro ⟨d, V, h⟩
    exact covariance_implies_finite_energy h

end Inflation.Bosonic

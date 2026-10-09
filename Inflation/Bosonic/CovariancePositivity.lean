import Inflation.Bosonic.CenteredNoisyCovariance
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! Positivity of the actual mixed-state moment and covariance Grams.
No canonical commutator or Gaussian covariance law is assumed here. -/
noncomputable section
namespace Inflation.Bosonic
open InnerProductSpace
open scoped ComplexOrder

/-- The complex Hilbert--Schmidt Gram is positive at every finite size. -/
theorem fock_hs_gram_posSemidef {ι κ α : Type*} [Finite α]
    (F : α → (FockSpace ι →L[ℂ] FockSpace κ))
    (hF : ∀ i, IsFockHilbertSchmidt (F i)) :
    Matrix.PosSemidef (fun i j : α => fockHSInner (F i) (F j)) := by
  exact Matrix.posSemidef_gram ℂ (fun i => hsColumns (F i) (hF i))

/-- Taking the real Gram preserves positivity, not just its diagonal. -/
theorem fock_hs_real_gram_posSemidef {ι κ α : Type*} [Finite α]
    (F : α → (FockSpace ι →L[ℂ] FockSpace κ))
    (hF : ∀ i, IsFockHilbertSchmidt (F i)) :
    Matrix.PosSemidef (fun i j : α => (fockHSInner (F i) (F j)).re) := by
  let : InnerProductSpace ℝ (lp (fun _ : ι => FockSpace κ) 2) :=
    InnerProductSpace.complexToReal
  exact Matrix.posSemidef_gram ℝ (fun i => hsColumns (F i) (hF i))

/-- Full covariance positivity follows from the unchanged mixed predicate. -/
theorem mixed_fock_covariance_posSemidef {rho : FockOperator (ℕ × ℕ)}
    {d : (Fin 2 × Fin 2) → ℝ}
    {V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ}
    (h : HasFockCovariance rho d V) : V.PosSemidef := by
  obtain ⟨_, _, _, F, hF, _, _, hV⟩ := h
  have he : V = fun i j => (fockHSInner (F i) (F j)).re := by
    funext i j
    exact hV i j
  rw [he]
  exact fock_hs_real_gram_posSemidef F hF

/-- The constructed finite-energy covariance is positive as a whole matrix. -/
theorem finite_energy_covariance_posSemidef (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) :
    Matrix.PosSemidef (finiteEnergyCovariance rho he) :=
  mixed_fock_covariance_posSemidef (finite_energy_density_covariance rho he)

/-- This complex Gram has actual centered quadrature images as its entries.
It is not yet identified with V+i Omega/2; that requires the canonical CCR. -/
theorem finite_energy_complex_moment_posSemidef (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) :
    Matrix.PosSemidef (fun i j : Fin 2 × Fin 2 =>
      fockHSInner (centeredDensityQuadrature rho he i) (centeredDensityQuadrature rho he j)) :=
  fock_hs_gram_posSemidef _ (centered_density_quadrature_hs rho he)

/-- The mean cannot be chosen independently of the same trace-one density. -/
theorem mixed_fock_mean_unique {rho : FockOperator (ℕ × ℕ)}
    {d e : (Fin 2 × Fin 2) → ℝ}
    {V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ}
    (hV : HasFockCovariance rho d V) (hW : HasFockCovariance rho e W) : d = e := by
  obtain ⟨ht, hp, htr, F, hF, hdomF, hmF, _⟩ := hV
  obtain ⟨_, _, _, G, hG, hdomG, hmG, _⟩ := hW
  let state : FockDensity (ℕ × ℕ) :=
    { operator := rho, traceClass := ht, positive := hp, trace_one := htr }
  have hQ : IsFockHilbertSchmidt (CFC.sqrt rho) := density_sqrt_hs state
  have hQQ : fockHSInner (CFC.sqrt rho) (CFC.sqrt rho) = 1 :=
    density_sqrt_hs_inner state
  funext i
  have hsum : F i + (d i : ℂ) • CFC.sqrt rho =
      G i + (e i : ℂ) • CFC.sqrt rho := by
    apply operator_ext_ket
    intro k
    exact quadrature_image_unique i (hdomF i k) (hdomG i k)
  have hpair := congrArg (fun A : FockOperator (ℕ × ℕ) =>
    fockHSInner (CFC.sqrt rho) A) hsum
  rw [fock_hs_inner_add_right _ _ _ hQ (hF i) (hs_smul _ _ hQ),
    fock_hs_inner_add_right _ _ _ hQ (hG i) (hs_smul _ _ hQ),
    fock_hs_inner_smul_right _ _ _ hQ hQ,
    fock_hs_inner_smul_right _ _ _ hQ hQ, hmF i, hmG i, hQQ,
    mul_one, mul_one, zero_add, zero_add] at hpair
  exact congrArg Complex.re hpair

/-- Both first and second moments are unique, without assuming the means equal. -/
theorem mixed_fock_moments_unique {rho : FockOperator (ℕ × ℕ)}
    {d e : (Fin 2 × Fin 2) → ℝ}
    {V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ}
    (hV : HasFockCovariance rho d V) (hW : HasFockCovariance rho e W) :
    d = e ∧ V = W := by
  have hd := mixed_fock_mean_unique hV hW
  subst e
  exact ⟨rfl, mixed_fock_covariance_unique hV hW⟩

/-- Every real linear combination of quadratures has nonnegative variance. -/
theorem mixed_fock_variance_nonneg {rho : FockOperator (ℕ × ℕ)}
    {d : (Fin 2 × Fin 2) → ℝ}
    {V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ}
    (h : HasFockCovariance rho d V) (x : (Fin 2 × Fin 2) → ℝ) :
    0 ≤ ∑ i, ∑ j, x i * V i j * x j := by
  have hx := (mixed_fock_covariance_posSemidef h).dotProduct_mulVec_nonneg x
  simpa only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial,
    Finset.mul_sum, mul_assoc] using hx

end Inflation.Bosonic

import Inflation.Bosonic.FiniteEnergyConverse

/-! The original coefficient graphs are symmetric on their common domain.
Both ladder images are recovered from the actual q and p images. This result
uses only the first-operator domains and the existing square-summable pairing.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace

lemma annihilation_image_of_quadrature_pair (s : Fin 2)
    {x q p : FockSpace (ℕ × ℕ)}
    (hq : HasQuadratureImage (s, 0) x q)
    (hp : HasQuadratureImage (s, 1) x p) :
    HasAnnihilationImage s x
      (((Real.sqrt 2 / 2 : ℝ) : ℂ) • (q + Complex.I • p)) := by
  have hk : (((Real.sqrt 2 / 2 : ℝ) : ℂ)) ^ 2 = (1 / 2 : ℂ) := by
    have hr : (Real.sqrt (2 : ℝ) / 2) ^ 2 = (1 : ℝ) / 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← Complex.ofReal_pow, hr]
    norm_num
  intro j
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_add,
    Pi.add_apply, hq j, hp j, quadratureCoefficient, ite_true,
    show (1 : Fin 2) ≠ 0 by decide, if_false]
  calc
    _ = (2 * (((Real.sqrt 2 / 2 : ℝ) : ℂ)) ^ 2) * annihilationCoefficient s x j := by
      ring_nf
      simp only [Complex.I_sq]
      ring
    _ = _ := by rw [hk]; ring

/-- Symmetry holds for the literal unbounded coefficient graphs on their
common q,p domain. No formal-adjoint or strong second-product premise is used. -/
theorem common_quadrature_pairing
    {x y : FockSpace (ℕ × ℕ)}
    (X Y : (Fin 2 × Fin 2) → FockSpace (ℕ × ℕ))
    (hX : ∀ i, HasQuadratureImage i x (X i))
    (hY : ∀ i, HasQuadratureImage i y (Y i)) (i : Fin 2 × Fin 2) :
    inner ℂ (X i) y = inner ℂ x (Y i) := by
  let k : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  let ax := k • (X (i.1, 0) + Complex.I • X (i.1, 1))
  let cx := k • (X (i.1, 0) - Complex.I • X (i.1, 1))
  let ay := k • (Y (i.1, 0) + Complex.I • Y (i.1, 1))
  let cy := k • (Y (i.1, 0) - Complex.I • Y (i.1, 1))
  have hax : HasAnnihilationImage i.1 x ax :=
    annihilation_image_of_quadrature_pair i.1 (hX (i.1, 0)) (hX (i.1, 1))
  have hcx : HasCreationImage i.1 x cx :=
    creation_image_of_quadrature_pair i.1 (hX (i.1, 0)) (hX (i.1, 1))
  have hay : HasAnnihilationImage i.1 y ay :=
    annihilation_image_of_quadrature_pair i.1 (hY (i.1, 0)) (hY (i.1, 1))
  have hcy : HasCreationImage i.1 y cy :=
    creation_image_of_quadrature_pair i.1 (hY (i.1, 0)) (hY (i.1, 1))
  have h1 : inner ℂ ax y = inner ℂ x cy := (ladder_image_pairing i.1 hax hcy).symm
  have h2 : inner ℂ cx y = inner ℂ x ay := by
    have hh := congrArg (starRingEnd ℂ) (ladder_image_pairing i.1 hay hcx)
    simpa only [inner_conj_symm] using hh
  rw [quadrature_image_eq i hax hcx (hX i), quadrature_image_eq i hay hcy (hY i)]
  split_ifs <;> simp only [inner_smul_left, inner_smul_right, inner_add_left,
    inner_add_right, inner_sub_left, inner_sub_right, map_mul, Complex.conj_ofReal,
    Complex.conj_I, h1, h2]
  · ring
  · ring

/-- The same real linear combination of the original graph images is symmetric. -/
theorem common_quadrature_combination_pairing
    {x y : FockSpace (ℕ × ℕ)}
    (X Y : (Fin 2 × Fin 2) → FockSpace (ℕ × ℕ))
    (hX : ∀ i, HasQuadratureImage i x (X i))
    (hY : ∀ i, HasQuadratureImage i y (Y i))
    (a : (Fin 2 × Fin 2) → ℝ) :
    inner ℂ (∑ i, (a i : ℂ) • X i) y =
      inner ℂ x (∑ i, (a i : ℂ) • Y i) := by
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, common_quadrature_pairing X Y hX hY]

end Inflation.Bosonic

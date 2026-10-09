import Inflation.Bosonic.ColumnPurification

/-! One-mode square-root moment domains in the original number basis.
The weight k+1 specifies summability and leaves oscillator energy conventions
unchanged. Product identities tie these coefficients to the original graphs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

def oneModeAnnihilationCoefficient (x : FockSpace ℕ) (k : ℕ) : ℂ :=
  (Real.sqrt ((k : ℝ) + 1) : ℂ) * x (k+1)

def oneModeCreationCoefficient (x : FockSpace ℕ) : ℕ → ℂ
  | 0 => 0
  | k+1 => (Real.sqrt ((k : ℝ) + 1) : ℂ) * x k

def oneModeQuadratureCoefficient (j : Fin 2) (x : FockSpace ℕ) (k : ℕ) : ℂ :=
  if j = 0 then ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
    (oneModeAnnihilationCoefficient x k + oneModeCreationCoefficient x k)
  else (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) *
    (oneModeCreationCoefficient x k - oneModeAnnihilationCoefficient x k)

def HasOneModeQuadratureImage (j : Fin 2) (x y : FockSpace ℕ) : Prop :=
  ∀ k, y k = oneModeQuadratureCoefficient j x k

lemma one_mode_product_coefficient_left (j : Fin 2) (x y : FockSpace ℕ) (m n : ℕ) :
    quadratureCoefficient (0,j) (fockProduct x y) (m,n) =
      oneModeQuadratureCoefficient j x m * y n := by
  fin_cases j <;> cases m <;>
    simp [quadratureCoefficient, annihilationCoefficient, creationCoefficient,
      oneModeQuadratureCoefficient, oneModeAnnihilationCoefficient,
      oneModeCreationCoefficient, fock_product_apply] <;> ring

lemma one_mode_product_coefficient_right (j : Fin 2) (x y : FockSpace ℕ) (m n : ℕ) :
    quadratureCoefficient (1,j) (fockProduct x y) (m,n) =
      x m * oneModeQuadratureCoefficient j y n := by
  fin_cases j <;> cases n <;>
    simp [quadratureCoefficient, annihilationCoefficient, creationCoefficient,
      oneModeQuadratureCoefficient, oneModeAnnihilationCoefficient,
      oneModeCreationCoefficient, fock_product_apply] <;> ring

lemma one_mode_product_image_left (j : Fin 2) {x X : FockSpace ℕ}
    (h : HasOneModeQuadratureImage j x X) (y : FockSpace ℕ) :
    HasQuadratureImage (0,j) (fockProduct x y) (fockProduct X y) := by
  rintro ⟨m,n⟩
  rw [one_mode_product_coefficient_left, fock_product_apply, h]

lemma one_mode_product_image_right (j : Fin 2) (x : FockSpace ℕ)
    {y Y : FockSpace ℕ} (h : HasOneModeQuadratureImage j y Y) :
    HasQuadratureImage (1,j) (fockProduct x y) (fockProduct x Y) := by
  rintro ⟨m,n⟩
  rw [one_mode_product_coefficient_right, fock_product_apply, h]

lemma one_mode_slice_coefficient (j : Fin 2) (x : FockSpace (ℕ × ℕ)) (m r : ℕ) :
    oneModeQuadratureCoefficient j (fockSlice r x) m =
      quadratureCoefficient (0,j) x (m,r) := by
  fin_cases j <;> cases m <;> rfl

lemma one_mode_slice_image (j : Fin 2) {x X : FockSpace (ℕ × ℕ)}
    (h : HasQuadratureImage (0,j) x X) (r : ℕ) :
    HasOneModeQuadratureImage j (fockSlice r x) (fockSlice r X) := by
  intro m
  rw [fock_slice_apply, h, one_mode_slice_coefficient]

/-- A second-moment domain on the same one-mode density operator. -/
def HasFiniteOneModeEnergy (rho : FockOperator ℕ) : Prop :=
  Summable (fun k : ℕ => ((k : ℝ)+1) * fockDiagonal rho k)

def oneModeAnnihilationRows (rho : FockOperator ℕ) (k : ℕ) : FockSpace ℕ :=
  (Real.sqrt ((k : ℝ)+1) : ℂ) • CFC.sqrt rho (ket (k+1))

def oneModeCreationRows (rho : FockOperator ℕ) : ℕ → FockSpace ℕ
  | 0 => 0
  | k+1 => (Real.sqrt ((k : ℝ)+1) : ℂ) • CFC.sqrt rho (ket k)

lemma one_mode_annihilation_rows_summable (rho : FockOperator ℕ) (hp : 0 ≤ rho)
    (he : HasFiniteOneModeEnergy rho) :
    Summable (fun k => ‖oneModeAnnihilationRows rho k‖^2) := by
  have hs := he.comp_injective Nat.succ_injective
  apply hs.of_nonneg_of_le (fun _ => sq_nonneg _)
  intro k
  rw [oneModeAnnihilationRows, norm_smul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity), density_sqrt_column_square hp]
  change ((k : ℝ)+1) * fockDiagonal rho (k+1) ≤
    (((k+1 : ℕ) : ℝ)+1) * fockDiagonal rho (k+1)
  apply mul_le_mul_of_nonneg_right _ (fock_diagonal_nonneg hp _)
  push_cast
  linarith

lemma one_mode_creation_rows_summable (rho : FockOperator ℕ) (hp : 0 ≤ rho)
    (he : HasFiniteOneModeEnergy rho) :
    Summable (fun k => ‖oneModeCreationRows rho k‖^2) := by
  apply (Nat.succ_injective.summable_iff (f := fun k => ‖oneModeCreationRows rho k‖^2) ?_).mp
  · have hsq (k : ℕ) : ‖oneModeCreationRows rho (Nat.succ k)‖^2 =
        ((k : ℝ)+1) * fockDiagonal rho k := by
      rw [oneModeCreationRows, norm_smul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by positivity), density_sqrt_column_square hp]
    simpa only [HasFiniteOneModeEnergy, Function.comp_def, hsq] using he
  · intro k hk
    cases k with
    | zero => simp [oneModeCreationRows]
    | succ k => exact False.elim (hk ⟨k,rfl⟩)

def oneModeAnnihilationOnSqrt (rho : FockOperator ℕ) (hp : 0 ≤ rho)
    (he : HasFiniteOneModeEnergy rho) : FockOperator ℕ :=
  fockRowOperator (oneModeAnnihilationRows rho) (one_mode_annihilation_rows_summable rho hp he)

def oneModeCreationOnSqrt (rho : FockOperator ℕ) (hp : 0 ≤ rho)
    (he : HasFiniteOneModeEnergy rho) : FockOperator ℕ :=
  fockRowOperator (oneModeCreationRows rho) (one_mode_creation_rows_summable rho hp he)

def oneModeQuadratureOnSqrt (rho : FockOperator ℕ) (hp : 0 ≤ rho)
    (he : HasFiniteOneModeEnergy rho) (j : Fin 2) : FockOperator ℕ :=
  if j = 0 then ((Real.sqrt 2 / 2 : ℝ) : ℂ) •
    (oneModeAnnihilationOnSqrt rho hp he + oneModeCreationOnSqrt rho hp he)
  else (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) •
    (oneModeCreationOnSqrt rho hp he - oneModeAnnihilationOnSqrt rho hp he)

theorem one_mode_quadrature_sqrt_hs (rho : FockOperator ℕ) (hp : 0 ≤ rho)
    (he : HasFiniteOneModeEnergy rho) (j : Fin 2) :
    IsFockHilbertSchmidt (oneModeQuadratureOnSqrt rho hp he j) := by
  have ha : IsFockHilbertSchmidt (oneModeAnnihilationOnSqrt rho hp he) :=
    (fock_row_operator_hs _ _).1
  have hc : IsFockHilbertSchmidt (oneModeCreationOnSqrt rho hp he) :=
    (fock_row_operator_hs _ _).1
  unfold oneModeQuadratureOnSqrt
  split_ifs
  · exact hs_smul _ _ (hs_add _ _ ha hc).1
  · exact hs_smul _ _ (hs_sub _ _ hc ha)

theorem one_mode_quadrature_sqrt_domain (rho : FockOperator ℕ) (hp : 0 ≤ rho)
    (he : HasFiniteOneModeEnergy rho) (j : Fin 2) (x : FockSpace ℕ) :
    HasOneModeQuadratureImage j (CFC.sqrt rho x) (oneModeQuadratureOnSqrt rho hp he j x) := by
  intro k
  have ha : oneModeAnnihilationOnSqrt rho hp he x k =
      oneModeAnnihilationCoefficient (CFC.sqrt rho x) k := by
    simp only [oneModeAnnihilationOnSqrt, fock_row_operator_apply,
      oneModeAnnihilationRows, inner_smul_left, Complex.conj_ofReal,
      density_sqrt_row_pair, oneModeAnnihilationCoefficient]
  have hc : oneModeCreationOnSqrt rho hp he x k =
      oneModeCreationCoefficient (CFC.sqrt rho x) k := by
    cases k <;> simp only [oneModeCreationOnSqrt, fock_row_operator_apply,
      oneModeCreationRows, inner_smul_left, Complex.conj_ofReal,
      density_sqrt_row_pair, oneModeCreationCoefficient, inner_zero_left]
  unfold oneModeQuadratureOnSqrt oneModeQuadratureCoefficient
  split_ifs <;> simp only [smul_apply, add_apply,
    sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    lp.coeFn_add, Pi.add_apply, lp.coeFn_sub, Pi.sub_apply, ha, hc]

end Inflation.Bosonic

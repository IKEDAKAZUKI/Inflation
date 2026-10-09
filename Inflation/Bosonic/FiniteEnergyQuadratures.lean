import Inflation.Bosonic.FockLadderIndices

/-! Actual Hilbert--Schmidt compositions of unbounded ladders and quadratures
with the CFC square root of any positive finite-energy density. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

def annihilationSqrtRows (rho : FockOperator (ℕ × ℕ)) (side : Fin 2) (p : ℕ × ℕ) :
    FockSpace (ℕ × ℕ) :=
  (Real.sqrt ((fockOccupation side p:ℝ)+1):ℂ) • CFC.sqrt rho (ket (fockRaise side p))

def creationSqrtRows (rho : FockOperator (ℕ × ℕ)) (side : Fin 2) (p : ℕ × ℕ) :
    FockSpace (ℕ × ℕ) :=
  if fockOccupation side p=0 then 0
  else (Real.sqrt (fockOccupation side p:ℝ):ℂ) • CFC.sqrt rho (ket (fockLower side p))

lemma annihilation_sqrt_row_square {rho : FockOperator (ℕ × ℕ)} (hp : 0≤rho)
    (side : Fin 2) (p : ℕ × ℕ) :
    ‖annihilationSqrtRows rho side p‖^2=
      ((fockOccupation side p:ℝ)+1)*fockDiagonal rho (fockRaise side p) := by
  rw [annihilationSqrtRows,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (by positivity : 0≤(fockOccupation side p:ℝ)+1),density_sqrt_column_square hp]

lemma creation_sqrt_raised_row_square {rho : FockOperator (ℕ × ℕ)} (hp : 0≤rho)
    (side : Fin 2) (p : ℕ × ℕ) :
    ‖creationSqrtRows rho side (fockRaise side p)‖^2=
      ((fockOccupation side p:ℝ)+1)*fockDiagonal rho p := by
  simp only [creationSqrtRows,fock_occupation_raise,Nat.add_eq_zero_iff,one_ne_zero,and_false,
    if_false,fock_lower_raise,Nat.cast_add,Nat.cast_one]
  rw [norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (by positivity : 0≤(fockOccupation side p:ℝ)+1),density_sqrt_column_square hp]

lemma annihilation_sqrt_rows_summable {rho : FockOperator (ℕ × ℕ)} (hp : 0≤rho)
    (he : HasFiniteFockEnergy rho) (side : Fin 2) :
    Summable (fun p=>‖annihilationSqrtRows rho side p‖^2) := by
  have hs := he.comp_injective (fock_raise_injective side)
  apply hs.of_nonneg_of_le (fun p=>sq_nonneg _)
  intro p
  rw [annihilation_sqrt_row_square hp]
  apply mul_le_mul_of_nonneg_right _ (fock_diagonal_nonneg hp _)
  change (fockOccupation side p:ℝ)+1≤fockEnergyWeight (fockRaise side p)
  rw [fock_raise_weight]
  linarith [fock_occupation_le_energy side p]

lemma creation_sqrt_rows_summable {rho : FockOperator (ℕ × ℕ)} (hp : 0≤rho)
    (he : HasFiniteFockEnergy rho) (side : Fin 2) :
    Summable (fun p=>‖creationSqrtRows rho side p‖^2) := by
  apply ((fock_raise_injective side).summable_iff (f:=fun p=>‖creationSqrtRows rho side p‖^2) ?_).mp
  · apply he.of_nonneg_of_le (fun p=>sq_nonneg _)
    intro p
    change ‖creationSqrtRows rho side (fockRaise side p)‖^2≤_
    rw [creation_sqrt_raised_row_square hp]
    exact mul_le_mul_of_nonneg_right (fock_occupation_le_energy side p) (fock_diagonal_nonneg hp p)
  · intro p hnot
    simp only [creationSqrtRows,fock_occupation_zero_of_not_range side p hnot,if_true,norm_zero]
    norm_num

def annihilationOnSqrt (rho : FockOperator (ℕ × ℕ)) (hp : 0≤rho)
    (he : HasFiniteFockEnergy rho) (side : Fin 2) : FockOperator (ℕ × ℕ) :=
  fockRowOperator (annihilationSqrtRows rho side) (annihilation_sqrt_rows_summable hp he side)

def creationOnSqrt (rho : FockOperator (ℕ × ℕ)) (hp : 0≤rho)
    (he : HasFiniteFockEnergy rho) (side : Fin 2) : FockOperator (ℕ × ℕ) :=
  fockRowOperator (creationSqrtRows rho side) (creation_sqrt_rows_summable hp he side)

lemma annihilation_on_sqrt_hs (rho : FockOperator (ℕ × ℕ)) (hp : 0≤rho)
    (he : HasFiniteFockEnergy rho) (side : Fin 2) : IsFockHilbertSchmidt (annihilationOnSqrt rho hp he side) :=
  (fock_row_operator_hs _ _).1

lemma creation_on_sqrt_hs (rho : FockOperator (ℕ × ℕ)) (hp : 0≤rho)
    (he : HasFiniteFockEnergy rho) (side : Fin 2) : IsFockHilbertSchmidt (creationOnSqrt rho hp he side) :=
  (fock_row_operator_hs _ _).1

/-- Domain inclusion holds on the whole range of sqrt(rho), not only kets. -/
theorem annihilation_on_sqrt_domain (rho : FockOperator (ℕ × ℕ)) (hp : 0≤rho)
    (he : HasFiniteFockEnergy rho) (side : Fin 2) (x : FockSpace (ℕ × ℕ)) :
    HasAnnihilationImage side (CFC.sqrt rho x) (annihilationOnSqrt rho hp he side x) := by
  intro p
  simp only [annihilationOnSqrt,fock_row_operator_apply,annihilationSqrtRows,inner_smul_left,
    density_sqrt_row_pair,annihilation_coefficient_index,Complex.conj_ofReal]

lemma creation_on_sqrt_domain (rho : FockOperator (ℕ × ℕ)) (hp : 0≤rho)
    (he : HasFiniteFockEnergy rho) (side : Fin 2) (x : FockSpace (ℕ × ℕ)) :
    HasCreationImage side (CFC.sqrt rho x) (creationOnSqrt rho hp he side x) := by
  intro p
  simp only [creationOnSqrt,fock_row_operator_apply,creationSqrtRows,creation_coefficient_index]
  by_cases hz : fockOccupation side p=0
  · simp only [if_pos hz,inner_zero_left]
  · simp only [if_neg hz,inner_smul_left,density_sqrt_row_pair,Complex.conj_ofReal]

/-- These bounded maps represent R_i sqrt(rho); R_i itself remains unbounded. -/
def quadratureOnSqrt (rho : FockOperator (ℕ × ℕ)) (hp : 0≤rho)
    (he : HasFiniteFockEnergy rho) (i : Fin 2 × Fin 2) : FockOperator (ℕ × ℕ) :=
  if i.2=0 then ((Real.sqrt 2/2:ℝ):ℂ) •
    (annihilationOnSqrt rho hp he i.1+creationOnSqrt rho hp he i.1)
  else (Complex.I*((Real.sqrt 2/2:ℝ):ℂ)) •
    (creationOnSqrt rho hp he i.1-annihilationOnSqrt rho hp he i.1)

lemma quadrature_on_sqrt_hs (rho : FockOperator (ℕ × ℕ)) (hp : 0≤rho)
    (he : HasFiniteFockEnergy rho) (i : Fin 2 × Fin 2) : IsFockHilbertSchmidt (quadratureOnSqrt rho hp he i) := by
  unfold quadratureOnSqrt
  split_ifs
  · exact hs_smul _ _ (hs_add _ _ (annihilation_on_sqrt_hs rho hp he i.1)
      (creation_on_sqrt_hs rho hp he i.1)).1
  · exact hs_smul _ _ (hs_sub _ _ (creation_on_sqrt_hs rho hp he i.1)
      (annihilation_on_sqrt_hs rho hp he i.1))

theorem quadrature_on_sqrt_domain (rho : FockOperator (ℕ × ℕ)) (hp : 0≤rho)
    (he : HasFiniteFockEnergy rho) (i : Fin 2 × Fin 2) (x : FockSpace (ℕ × ℕ)) :
    HasQuadratureImage i (CFC.sqrt rho x) (quadratureOnSqrt rho hp he i x) := by
  intro p
  unfold quadratureOnSqrt quadratureCoefficient
  have ha := annihilation_on_sqrt_domain rho hp he i.1 x p
  have hc := creation_on_sqrt_domain rho hp he i.1 x p
  split_ifs <;> simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    lp.coeFn_add,Pi.add_apply,lp.coeFn_sub,Pi.sub_apply,ha,hc]

/-- No pure-state or Gaussianity hypothesis is present. -/
theorem finite_energy_quadrature_images (rho : FockOperator (ℕ × ℕ)) (hp : 0≤rho)
    (he : HasFiniteFockEnergy rho) :
    ∃ F : (Fin 2 × Fin 2) → FockOperator (ℕ × ℕ),
      (∀ i,IsFockHilbertSchmidt (F i)) ∧
      (∀ i x,HasQuadratureImage i (CFC.sqrt rho x) (F i x)) :=
  ⟨quadratureOnSqrt rho hp he,quadrature_on_sqrt_hs rho hp he,quadrature_on_sqrt_domain rho hp he⟩

/-- The positive-PT sign route obtains its unbounded second-moment domains
from the original density's energy and the actual PT coefficients. -/
theorem positive_pt_quadrature_images {rho T : FockOperator (ℕ × ℕ)}
    (hPT : HasReferencePartialTranspose rho T) (hp : 0≤T) (he : HasFiniteFockEnergy rho) :
    ∃ F : (Fin 2 × Fin 2) → FockOperator (ℕ × ℕ),
      (∀ i,IsFockHilbertSchmidt (F i)) ∧
      (∀ i x,HasQuadratureImage i (CFC.sqrt T x) (F i x)) :=
  finite_energy_quadrature_images T hp ((reference_pt_finite_energy hPT).mpr he)

end Inflation.Bosonic

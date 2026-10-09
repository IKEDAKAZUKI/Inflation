import Inflation.Bosonic.WeakLadderForms

/-! The canonical commutators are identities of quadratic forms on the
common first-ladder graph domain. Strong products are not used. -/
noncomputable section
namespace Inflation.Bosonic
open InnerProductSpace
open scoped ComplexOrder

/-- Algebraic conversion of ladder norm balance to the q,p weak commutator. -/
lemma quadrature_pair_skew {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a c : E) (s : ℝ) :
    inner ℂ ((s:ℂ) • (a+c)) ((Complex.I*(s:ℂ)) • (c-a))-
      inner ℂ ((Complex.I*(s:ℂ)) • (c-a)) ((s:ℂ) • (a+c))=
      (2*(s:ℂ)^2)*Complex.I*((‖c‖:ℂ)^2-(‖a‖:ℂ)^2) := by
  simp only [inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,
    inner_sub_left,inner_sub_right,map_mul,Complex.conj_ofReal,Complex.conj_I,
    inner_self_eq_norm_sq_to_K]
  ring_nf
  rfl

/-- Literal q,p weak CCR, including the vacuum contribution. -/
theorem weak_same_mode_ccr (side : Fin 2) {psi a c q p : FockSpace (ℕ × ℕ)}
    (ha : HasAnnihilationImage side psi a) (hc : HasCreationImage side psi c)
    (hq : HasQuadratureImage (side,0) psi q) (hp : HasQuadratureImage (side,1) psi p) :
    inner ℂ q p-inner ℂ p q=Complex.I*(‖psi‖:ℂ)^2 := by
  rw [quadrature_image_eq (side,0) ha hc hq,quadrature_image_eq (side,1) ha hc hp]
  simp only [Prod.snd,one_ne_zero,if_false,if_true]
  rw [quadrature_pair_skew]
  have hnorm : (‖c‖:ℂ)^2=(‖a‖:ℂ)^2+(‖psi‖:ℂ)^2 := by
    exact_mod_cast ladder_norm_difference side ha hc
  have hs : (Real.sqrt 2:ℂ)^2=2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  push_cast
  rw [hnorm]
  linear_combination Complex.I*(‖psi‖:ℂ)^2/2 * hs

/-- Cross-mode q,p forms commute using absolutely convergent ladder pairings. -/
theorem weak_cross_mode_ccr {psi : FockSpace (ℕ × ℕ)}
    (a c : Fin 2 → FockSpace (ℕ × ℕ))
    (ha : ∀ s,HasAnnihilationImage s psi (a s))
    (hc : ∀ s,HasCreationImage s psi (c s))
    (b d : Fin 2) {u v : FockSpace (ℕ × ℕ)}
    (hu : HasQuadratureImage (0,b) psi u) (hv : HasQuadratureImage (1,d) psi v) :
    inner ℂ u v-inner ℂ v u=0 := by
  have hcc := cross_creation_pairing (hc 0) (hc 1) (ha 1) (ha 0)
  have hca := cross_anomalous_pairing (hc 0) (hc 1) (ha 0) (ha 1)
  have hcc' : inner ℂ (c 1) (c 0)=inner ℂ (a 0) (a 1) := by
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) hcc
  have hca' : inner ℂ (a 1) (c 0)=inner ℂ (a 0) (c 1) := by
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) hca
  rw [quadrature_image_eq (0,b) (ha 0) (hc 0) hu,
    quadrature_image_eq (1,d) (ha 1) (hc 1) hv]
  fin_cases b <;> fin_cases d <;>
    norm_num <;>
    simp only [Prod.snd,↓reduceIte,inner_smul_left,inner_smul_right,
      inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
      map_mul,Complex.conj_ofReal,Complex.conj_I,hcc,hcc',hca,hca'] <;> ring

/-- All sixteen canonical form identities on the actual common ladder domain.
The RHS contains the norm of the actual vector, not an assumed unit norm. -/
theorem weak_fock_ccr {psi : FockSpace (ℕ × ℕ)}
    (a c : Fin 2 → FockSpace (ℕ × ℕ))
    (ha : ∀ s,HasAnnihilationImage s psi (a s))
    (hc : ∀ s,HasCreationImage s psi (c s))
    (R : (Fin 2 × Fin 2) → FockSpace (ℕ × ℕ))
    (hR : ∀ i,HasQuadratureImage i psi (R i)) (i j : Fin 2 × Fin 2) :
    inner ℂ (R i) (R j)-inner ℂ (R j) (R i)=
      Complex.I*(Inflation.omega4 i j:ℂ)*(‖psi‖:ℂ)^2 := by
  have hsame := fun s=>weak_same_mode_ccr s (ha s) (hc s) (hR (s,0)) (hR (s,1))
  have hcross := fun b d=>weak_cross_mode_ccr a c ha hc b d (hR (0,b)) (hR (1,d))
  rcases i with ⟨s,b⟩
  rcases j with ⟨t,d⟩
  fin_cases s <;> fin_cases t <;> fin_cases b <;> fin_cases d <;>
    norm_num [Inflation.omega4,Inflation.Mat2.omega] <;>
    first | exact hsame _ | exact hcross _ _ | linear_combination -hsame 0 |
      linear_combination -hsame 1 | linear_combination -hcross 0 0 |
      linear_combination -hcross 0 1 | linear_combination -hcross 1 0 |
      linear_combination -hcross 1 1

end Inflation.Bosonic

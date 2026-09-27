import Mukanov.Bosonic.ExponentialLadder
import Mukanov.Bosonic.ExponentialProducts
import Mukanov.Bosonic.TMSVQuadratures

/-! Actual coherent product vectors in the original two-mode quadrature graphs.
The old annihilation, creation and quadrature coefficient definitions are used
literally.  Their square-summable images are constructed, not supplied as fields.
The vacuum and either zero amplitude are included without division by amplitudes.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open InnerProductSpace

/-- Actual vector in the same system--reference Fock space. -/
def exponentialProduct (z w : ℂ) : FockSpace (ℕ × ℕ) :=
  fockProduct (exponentialVector z) (exponentialVector w)

/-- Actual creation image, constructed from the Hilbert-valued derivative. -/
def exponentialProductCreation (side : Fin 2) (z w : ℂ) : FockSpace (ℕ × ℕ) :=
  if side = 0 then fockProduct (exponentialDerivative z) (exponentialVector w)
  else fockProduct (exponentialVector z) (exponentialDerivative w)

/-- Actual annihilation image; its eigenvalue is the amplitude on that factor. -/
def exponentialProductAnnihilation (side : Fin 2) (z w : ℂ) : FockSpace (ℕ × ℕ) :=
  (if side = 0 then z else w) • exponentialProduct z w

/-- The old lowering graph, with no separate domain assumption. -/
theorem exponential_product_annihilation (side : Fin 2) (z w : ℂ) :
    HasAnnihilationImage side (exponentialProduct z w)
      (exponentialProductAnnihilation side z w) := by
  intro p
  rcases p with ⟨i,j⟩
  by_cases hs : side = 0
  · simp only [exponentialProductAnnihilation, hs, if_true,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, exponentialProduct,
      fock_product_apply, annihilationCoefficient]
    have h := congrArg (fun a : ℂ => a * exponentialVector w j)
      (exponential_annihilation_coefficient z i)
    simpa only [mul_assoc] using! h.symm
  · simp only [exponentialProductAnnihilation, hs, if_false,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, exponentialProduct,
      fock_product_apply, annihilationCoefficient]
    rw [mul_left_comm (Real.sqrt (j+1:ℝ) : ℂ), exponential_annihilation_coefficient]
    ring

/-- The old raising graph is an actual l2 image on both factors. -/
theorem exponential_product_creation (side : Fin 2) (z w : ℂ) :
    HasCreationImage side (exponentialProduct z w)
      (exponentialProductCreation side z w) := by
  intro p
  rcases p with ⟨i,j⟩
  by_cases hs : side = 0
  · cases i with
    | zero => simp [exponentialProductCreation, hs, exponentialProduct,
        creationCoefficient, fock_product_apply]
    | succ i =>
      simp only [exponentialProductCreation, hs, if_true, exponentialProduct,
        fock_product_apply, creationCoefficient, exponential_creation_coefficient]
      ring
  · cases j with
    | zero => simp [exponentialProductCreation, hs, exponentialProduct,
        creationCoefficient, fock_product_apply]
    | succ j =>
      simp only [exponentialProductCreation, hs, if_false, exponentialProduct,
        fock_product_apply, creationCoefficient, exponential_creation_coefficient]
      ring

/-- Canonical quadrature images in the original q,p convention. -/
def exponentialProductQuadrature (i : Fin 2 × Fin 2) (z w : ℂ) : FockSpace (ℕ × ℕ) :=
  if i.2 = 0 then
    ((Real.sqrt 2 / 2 : ℝ) : ℂ) •
      (exponentialProductAnnihilation i.1 z w + exponentialProductCreation i.1 z w)
  else
    (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) •
      (exponentialProductCreation i.1 z w - exponentialProductAnnihilation i.1 z w)

/-- Each q/p image belongs to the *existing* unbounded graph, as a conclusion. -/
theorem exponential_product_quadrature (i : Fin 2 × Fin 2) (z w : ℂ) :
    HasQuadratureImage i (exponentialProduct z w) (exponentialProductQuadrature i z w) := by
  intro p
  have ha := exponential_product_annihilation i.1 z w p
  have hc := exponential_product_creation i.1 z w p
  unfold exponentialProductQuadrature quadratureCoefficient
  split_ifs <;> simp only [lp.coeFn_smul, lp.coeFn_add, lp.coeFn_sub,
    Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, ha, hc]

/-- The simultaneous old-quadrature test family is Hilbert-dense in the original two-mode space. -/
theorem exponential_product_quadrature_core_dense :
    (Submodule.span ℂ (Set.range (fun p : ℂ × ℂ =>
      exponentialProduct p.1 p.2))).topologicalClosure = ⊤ :=
  exponential_product_total

end Mukanov.Bosonic

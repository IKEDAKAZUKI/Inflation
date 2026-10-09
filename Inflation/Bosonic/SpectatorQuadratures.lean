import Inflation.Bosonic.PreparedKrausPurification
import Inflation.Bosonic.OneModeMomentDomain
import Inflation.Bosonic.WeylAffineTransport

/-! Original quadrature graphs with an external reference spectator.
The unitary acts on S,E. Coordinate extraction traces E and retains R. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

@[simp] lemma inserted_environment_slice (x : FockSpace (ℕ × ℕ)) (q : FockSpace ℕ) (r : ℕ) :
    fockSlice r (insertEnvironmentVector x q) = fockProduct (fockSlice r x) q := by
  apply lp.ext
  funext p
  rcases p with ⟨s,e⟩
  rfl

@[simp] lemma prepared_joint_component
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (x : FockSpace (ℕ × ℕ)) (q : FockSpace ℕ) (s r e : ℕ) :
    preparedJointVector U x q ((s,r),e) = U (fockProduct (fockSlice r x) q) (s,e) := by
  change fockAmplifyMap U.toLinearIsometry.toContinuousLinearMap
    (insertEnvironmentVector x q) ((s,e),r) = _
  rw [fock_amplify_map_apply, inserted_environment_slice]
  rfl

/-- The bounded map on each spectator slice uses the actual Hilbert unitary. -/
def preparedFiber (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (q : FockSpace ℕ) : FockSpace ℕ →L[ℂ] FockSpace (ℕ × ℕ) :=
  U.toLinearIsometry.toContinuousLinearMap.comp (fockRightEmbed q)

lemma prepared_fiber_component
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (x : FockSpace (ℕ × ℕ)) (q : FockSpace ℕ) (s r e : ℕ) :
    preparedJointVector U x q ((s,r),e) = preparedFiber U q (fockSlice r x) (s,e) :=
  prepared_joint_component U x q s r e

lemma prepared_system_coefficient
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (x : FockSpace (ℕ × ℕ)) (q : FockSpace ℕ) (j : Fin 2) (s r e : ℕ) :
    quadratureCoefficient (0,j) (fockSlice e (preparedJointVector U x q)) (s,r) =
      quadratureCoefficient (0,j) (U (fockProduct (fockSlice r x) q)) (s,e) := by
  fin_cases j <;> cases s <;>
    simp only [quadratureCoefficient, annihilationCoefficient, creationCoefficient,
      ite_true, Prod.fst, Prod.snd, fock_slice_apply, prepared_joint_component]

def referenceAnnihilationSlice (x : FockSpace (ℕ × ℕ)) (r : ℕ) : FockSpace ℕ :=
  (Real.sqrt ((r : ℝ)+1) : ℂ) • fockSlice (r+1) x

def referenceCreationSlice (x : FockSpace (ℕ × ℕ)) : ℕ → FockSpace ℕ
  | 0 => 0
  | r+1 => (Real.sqrt ((r : ℝ)+1) : ℂ) • fockSlice r x

def referenceQuadratureSlice (j : Fin 2) (x : FockSpace (ℕ × ℕ)) (r : ℕ) : FockSpace ℕ :=
  if j = 0 then ((Real.sqrt 2 / 2 : ℝ) : ℂ) •
    (referenceAnnihilationSlice x r + referenceCreationSlice x r)
  else (Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) •
    (referenceCreationSlice x r - referenceAnnihilationSlice x r)

lemma reference_quadrature_slice_formula (j : Fin 2) {x X : FockSpace (ℕ × ℕ)}
    (hX : HasQuadratureImage (1,j) x X) (r : ℕ) :
    fockSlice r X = referenceQuadratureSlice j x r := by
  apply lp.ext
  funext s
  rw [fock_slice_apply, hX]
  fin_cases j <;> cases r <;>
    simp [quadratureCoefficient, annihilationCoefficient, creationCoefficient,
      referenceQuadratureSlice, referenceAnnihilationSlice, referenceCreationSlice,
      lp.coeFn_smul, lp.coeFn_add, lp.coeFn_sub, fock_slice_apply] <;> ring

/-- Reference quadratures commute through the actual system--environment map. -/
theorem prepared_reference_graph
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    {x X : FockSpace (ℕ × ℕ)} (q : FockSpace ℕ) (j : Fin 2)
    (hX : HasQuadratureImage (1,j) x X) (e : ℕ) :
    HasQuadratureImage (1,j) (fockSlice e (preparedJointVector U x q))
      (fockSlice e (preparedJointVector U X q)) := by
  rintro ⟨s,r⟩
  rw [fock_slice_apply, prepared_fiber_component, reference_quadrature_slice_formula j hX r]
  fin_cases j <;> cases r <;>
    simp [quadratureCoefficient, annihilationCoefficient, creationCoefficient,
      referenceQuadratureSlice, referenceAnnihilationSlice, referenceCreationSlice,
      fock_slice_apply, prepared_fiber_component, map_smul, map_add, map_sub] <;>
    simp only [preparedFiber, ContinuousLinearMap.comp_apply, fock_right_embed_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry] <;> ring

/-- The actual first-system-quadrature image before tracing the environment. -/
def preparedSystemQuadrature
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ)
    (x : FockSpace (ℕ × ℕ)) (X : TwoModeQuadratureIndex → FockSpace (ℕ × ℕ))
    (q : FockSpace ℕ) (Q : Fin 2 → FockSpace ℕ) (j : Fin 2) :
    FockSpace ((ℕ × ℕ) × ℕ) :=
  (∑ k : Fin 2, (S (0,j) (0,k) : ℂ) • preparedJointVector U (X (0,k)) q) +
  (∑ k : Fin 2, (S (0,j) (1,k) : ℂ) • preparedJointVector U x (Q k))

/-- The original S,E graph action is lifted through every spectator slice. -/
theorem prepared_system_graph
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ)
    (hU : ∀ (y : FockSpace (ℕ × ℕ)) (Y : TwoModeQuadratureIndex → FockSpace (ℕ × ℕ)),
      (∀ i, HasQuadratureImage i y (Y i)) → ∀ i,
      HasQuadratureImage i (U y) (U (∑ k, (S i k : ℂ) • Y k)))
    (x : FockSpace (ℕ × ℕ)) (X : TwoModeQuadratureIndex → FockSpace (ℕ × ℕ))
    (hX : ∀ i, HasQuadratureImage i x (X i))
    (q : FockSpace ℕ) (Q : Fin 2 → FockSpace ℕ)
    (hQ : ∀ j, HasOneModeQuadratureImage j q (Q j)) (j : Fin 2) (e : ℕ) :
    HasQuadratureImage (0,j) (fockSlice e (preparedJointVector U x q))
      (fockSlice e (preparedSystemQuadrature U S x X q Q j)) := by
  rintro ⟨s,r⟩
  let Y : TwoModeQuadratureIndex → FockSpace (ℕ × ℕ) := fun i =>
    if i.1 = 0 then fockProduct (fockSlice r (X (0,i.2))) q
    else fockProduct (fockSlice r x) (Q i.2)
  have hY : ∀ i, HasQuadratureImage i (fockProduct (fockSlice r x) q) (Y i) := by
    rintro ⟨i,k⟩
    fin_cases i
    · exact one_mode_product_image_left k (one_mode_slice_image k (hX (0,k)) r) q
    · exact one_mode_product_image_right k _ (hQ k)
  have hu := hU (fockProduct (fockSlice r x) q) Y hY (0,j) (s,e)
  rw [prepared_system_coefficient, ← hu]
  simp only [fock_slice_apply, preparedSystemQuadrature, lp.coeFn_add, Pi.add_apply,
    lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    prepared_joint_component, Fintype.sum_prod_type, Fin.sum_univ_two,
    Y, Prod.fst, Prod.snd, ite_true, show (1 : Fin 2) ≠ 0 by decide, if_false,
    map_add, map_smul]

end Inflation.Bosonic

import Inflation.Bosonic.WeylAffineTransport

/-! A joint unitary commuting with the ancillary Weyl algebra restricts to an
actual one-mode unitary. Vacuum-subspace invariance is proved on the original
coherent core using the established strong generators, then extended by
boundedness. Both forward and inverse invariance are proved before compression. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open InnerProductSpace Filter Topology

abbrev JointFockUnitary := FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ)

def CommutesAncilla (U : JointFockUnitary) : Prop :=
  ∀ (a : ℂ) (x : FockSpace (ℕ × ℕ)),
    jointDisplacement 0 a (U x) = U (jointDisplacement 0 a x)

lemma commutes_ancilla_inverse (U : JointFockUnitary) (hU : CommutesAncilla U) :
    CommutesAncilla U.symm := by
  intro a x
  apply U.injective
  rw [← hU, U.apply_symm_apply, U.apply_symm_apply]

/-- Canonical isometric insertion of the number vacuum, on every vector. -/
def ancillaVacuumInsert : FockSpace ℕ →L[ℂ] FockSpace (ℕ × ℕ) := fockRightEmbed (ket 0)
def ancillaVacuumExtract : FockSpace (ℕ × ℕ) →L[ℂ] FockSpace ℕ := fockSlice 0

@[simp] lemma ancilla_vacuum_extract_insert (x : FockSpace ℕ) :
    ancillaVacuumExtract (ancillaVacuumInsert x) = x := by
  simp [ancillaVacuumExtract, ancillaVacuumInsert]

@[simp] lemma ancilla_vacuum_insert_norm (x : FockSpace ℕ) : ‖ancillaVacuumInsert x‖ = ‖x‖ := by
  simp [ancillaVacuumInsert]

lemma ancilla_vacuum_insert_injective : Function.Injective ancillaVacuumInsert :=
  Function.LeftInverse.injective ancilla_vacuum_extract_insert

/-- The literal ancillary annihilation graph has exactly the vacuum subspace. -/
lemma ancilla_zero_annihilation (x : FockSpace (ℕ × ℕ))
    (hx : HasAnnihilationImage 1 x 0) : ancillaVacuumInsert (ancillaVacuumExtract x) = x := by
  apply lp.ext
  funext p
  rcases p with ⟨m,n⟩
  cases n with
  | zero => simp [ancillaVacuumInsert, ancillaVacuumExtract, fock_product_apply, ket_apply]
  | succ n =>
    have h := hx (m,n)
    have hs : (Real.sqrt ((n:ℝ)+1) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by positivity : 0 < (n:ℝ)+1)).ne'
    have hz : x (m,n+1) = 0 := by
      have hh : (Real.sqrt ((n:ℝ)+1) : ℂ) * x (m,n+1) = 0 := by
        simpa [annihilationCoefficient] using h.symm
      exact (mul_eq_zero.mp hh).resolve_left hs
    simp [ancillaVacuumInsert, ancillaVacuumExtract, fock_product_apply, ket_apply, hz]

lemma ancilla_core_graph (U : JointFockUnitary) (hU : CommutesAncilla U)
    (z : ℂ) (j : Fin 2) :
    HasQuadratureImage (1,j) (U (exponentialProduct z 0))
      (U (exponentialProductQuadrature (1,j) z 0)) := by
  apply quadrature_graph_of_weyl_derivative
  have hg := joint_weyl_exponential_generator (quadratureDirection (1,j)) z 0
  simp [quadratureDirection] at hg
  have hd := ((U : FockSpace (ℕ × ℕ) →L[ℂ] FockSpace (ℕ × ℕ)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) hg
  have hf : (fun t : ℝ => jointWeyl (t • quadratureDirection (1,j)) (U (exponentialProduct z 0))) =
      (fun t : ℝ => U (jointWeyl (t • quadratureDirection (1,j)) (exponentialProduct z 0))) := by
    funext t
    have ha : jointWeylAmplitude (t • quadratureDirection (1,j)) 0 = 0 := by
      simp [jointWeylAmplitude, quadratureDirection, weylAmplitude]
    simp only [jointWeyl, ha]
    exact hU _ _
  rw [hf]
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.coe_coe, map_smul] using! hd

lemma ancilla_core_invariant (U : JointFockUnitary) (hU : CommutesAncilla U) (z : ℂ) :
    ancillaVacuumInsert (ancillaVacuumExtract (U (ancillaVacuumInsert (exponentialVector z)))) =
      U (ancillaVacuumInsert (exponentialVector z)) := by
  have h := annihilation_image_of_quadrature_pair 1
    (ancilla_core_graph U hU z 0) (ancilla_core_graph U hU z 1)
  have hz : exponentialProductQuadrature (1,0) z 0 +
      Complex.I • exponentialProductQuadrature (1,1) z 0 = 0 := by
    simp only [exponentialProductQuadrature, ite_true,
      show (1:Fin 2) ≠ 0 by decide, if_false,
      exponentialProductAnnihilation, zero_smul, zero_add, sub_zero, smul_smul,
      ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_smul, add_neg_cancel]
  have he : U (exponentialProductQuadrature (1,0) z 0) +
      Complex.I • U (exponentialProductQuadrature (1,1) z 0) = 0 := by
    rw [← map_smul, ← map_add, hz, map_zero]
  rw [he, smul_zero] at h
  have r := ancilla_zero_annihilation _ h
  simpa only [ancillaVacuumInsert, fock_right_embed_apply, exponentialProduct,
    exponential_vector_zero] using r

/-- Bounded extension proves vacuum-subspace invariance for arbitrary input vectors. -/
theorem ancilla_vacuum_invariant (U : JointFockUnitary) (hU : CommutesAncilla U)
    (x : FockSpace ℕ) :
    ancillaVacuumInsert (ancillaVacuumExtract (U (ancillaVacuumInsert x))) = U (ancillaVacuumInsert x) := by
  let A := (U : FockSpace (ℕ × ℕ) →L[ℂ] FockSpace (ℕ × ℕ)).comp ancillaVacuumInsert
  have eq : (ancillaVacuumInsert.comp ancillaVacuumExtract).comp A = A := by
    apply ContinuousLinearMap.ext
    intro y
    refine exponential_synthesis_dense.induction_on y
      (isClosed_eq (((ancillaVacuumInsert.comp ancillaVacuumExtract).comp A).continuous) A.continuous) ?_
    intro f
    simp only [exponentialSynthesis, Finsupp.linearCombination_apply, Finsupp.sum,
      map_sum, map_smul, ContinuousLinearMap.comp_apply]
    apply Finset.sum_congr rfl
    intro z _
    congr 1
    exact ancilla_core_invariant U hU z
  exact congrArg (fun F : FockSpace ℕ →L[ℂ] FockSpace (ℕ × ℕ) => F x) eq

def ancillaCompression (U : JointFockUnitary) : FockOperator ℕ :=
  ancillaVacuumExtract.comp ((U : FockSpace (ℕ × ℕ) →L[ℂ] FockSpace (ℕ × ℕ)).comp ancillaVacuumInsert)

lemma ancilla_compression_inverse (U : JointFockUnitary) (hU : CommutesAncilla U)
    (x : FockSpace ℕ) : ancillaCompression U.symm (ancillaCompression U x) = x := by
  change ancillaVacuumExtract (U.symm (ancillaVacuumInsert (ancillaVacuumExtract (U (ancillaVacuumInsert x))))) = x
  rw [ancilla_vacuum_invariant U hU, U.symm_apply_apply, ancilla_vacuum_extract_insert]

lemma ancilla_compression_norm (U : JointFockUnitary) (hU : CommutesAncilla U)
    (x : FockSpace ℕ) : ‖ancillaCompression U x‖ = ‖x‖ := by
  rw [← ancilla_vacuum_insert_norm]
  change ‖ancillaVacuumInsert (ancillaVacuumExtract (U (ancillaVacuumInsert x)))‖ = _
  rw [ancilla_vacuum_invariant U hU, U.norm_map, ancilla_vacuum_insert_norm]

/-- Surjectivity and isometry follow from both proved invariant subspaces. -/
def ancillaRestrictedUnitary (U : JointFockUnitary) (hU : CommutesAncilla U) :
    FockSpace ℕ ≃ₗᵢ[ℂ] FockSpace ℕ where
  toLinearEquiv :=
    { (ancillaCompression U).toLinearMap with
      invFun := ancillaCompression U.symm
      left_inv := ancilla_compression_inverse U hU
      right_inv := by
        intro x
        exact ancilla_compression_inverse U.symm (commutes_ancilla_inverse U hU) x }
  norm_map' := ancilla_compression_norm U hU

@[simp] theorem ancilla_restricted_intertwines (U : JointFockUnitary) (hU : CommutesAncilla U)
    (x : FockSpace ℕ) : ancillaVacuumInsert (ancillaRestrictedUnitary U hU x) =
      U (ancillaVacuumInsert x) := ancilla_vacuum_invariant U hU x

end Inflation.Bosonic

import Inflation.Bosonic.TMSVCharacteristic
import Inflation.Bosonic.CoherentUnitary

/-! The original two-mode displacement is a unitary representation up to phase.
Its orbit through any nonzero vector is total, proved using the established
trace-class characteristic injectivity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open FockTraceClass

lemma joint_displacement_comp (a b c d : ℂ) :
    (jointDisplacement a b).comp (jointDisplacement c d) =
      (displacementPhase a c * displacementPhase b d) • jointDisplacement (a + c) (b + d) := by
  apply joint_operator_ext_exponential
  rintro ⟨u, v⟩
  have h1 := congrArg (fun A : FockOperator ℕ => A (exponentialVector u)) (displacement_comp a c)
  have h2 := congrArg (fun A : FockOperator ℕ => A (exponentialVector v)) (displacement_comp b d)
  simp only [ContinuousLinearMap.comp_apply, smul_apply] at h1 h2
  simp only [ContinuousLinearMap.comp_apply, smul_apply, jointDisplacement,
    jointExponential, fock_tensor_product, h1, h2,
    fock_product_smul_left, fock_product_smul_right, smul_smul, mul_comm]

@[simp] lemma joint_displacement_zero :
    jointDisplacement 0 0 = ContinuousLinearMap.id ℂ (FockSpace (ℕ × ℕ)) := by
  apply joint_operator_ext_exponential
  rintro ⟨u, v⟩
  simp only [jointDisplacement, jointExponential, fock_tensor_product,
    displacement_zero, ContinuousLinearMap.id_apply]

@[simp] lemma joint_displacement_left_inverse (a b : ℂ) (x : FockSpace (ℕ × ℕ)) :
    jointDisplacement (-a) (-b) (jointDisplacement a b x) = x := by
  have h := congrArg (fun A : FockOperator (ℕ × ℕ) => A x)
    (joint_displacement_comp (-a) (-b) a b)
  simpa [displacementPhase, mul_comm] using h

@[simp] lemma joint_displacement_right_inverse (a b : ℂ) (x : FockSpace (ℕ × ℕ)) :
    jointDisplacement a b (jointDisplacement (-a) (-b) x) = x := by
  simpa using joint_displacement_left_inverse (-a) (-b) x

lemma joint_displacement_gram (a b : ℂ) (p q : ℂ × ℂ) :
    inner ℂ (jointDisplacement a b (jointExponential p))
        (jointDisplacement a b (jointExponential q)) =
      inner ℂ (jointExponential p) (jointExponential q) := by
  simp only [jointDisplacement, jointExponential, fock_tensor_product,
    fock_product_inner, displacement_inner]

lemma joint_displacement_norm (a b : ℂ) (x : FockSpace (ℕ × ℕ)) :
    ‖jointDisplacement a b x‖ = ‖x‖ := by
  have h : coherentFamilyLift (fun p => jointDisplacement a b (jointExponential p)) =
      jointDisplacement a b := by
    apply joint_operator_ext_exponential
    exact coherent_family_lift_exponential _ (joint_displacement_gram a b)
  rw [← h]
  exact coherent_family_lift_norm _ (joint_displacement_gram a b) x

/-- Both norm preservation and the inverse hold on every original Fock vector. -/
def jointDisplacementUnitary (a b : ℂ) :
    FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ) where
  toLinearEquiv :=
    { (jointDisplacement a b).toLinearMap with
      invFun := jointDisplacement (-a) (-b)
      left_inv := joint_displacement_left_inverse a b
      right_inv := joint_displacement_right_inverse a b }
  norm_map' := joint_displacement_norm a b

lemma joint_displacement_inner (a b : ℂ) (x y : FockSpace (ℕ × ℕ)) :
    inner ℂ (jointDisplacement a b x) (jointDisplacement a b y) = inner ℂ x y :=
  (jointDisplacementUnitary a b).inner_map_map x y

lemma joint_displacement_cross_inner (a b c d : ℂ) (x : FockSpace (ℕ × ℕ)) :
    inner ℂ (jointDisplacement a b x) (jointDisplacement c d x) =
      (displacementPhase (-a) c * displacementPhase (-b) d) *
        inner ℂ x (jointDisplacement (c - a) (d - b) x) := by
  have h := congrArg (fun A : FockOperator (ℕ × ℕ) => A x)
    (joint_displacement_comp (-a) (-b) c d)
  simp only [ContinuousLinearMap.comp_apply, smul_apply] at h
  calc
    _ = inner ℂ (jointDisplacement (-a) (-b) (jointDisplacement a b x))
        (jointDisplacement (-a) (-b) (jointDisplacement c d x)) :=
      (joint_displacement_inner (-a) (-b)
        (jointDisplacement a b x) (jointDisplacement c d x)).symm
    _ = _ := by
      rw [joint_displacement_left_inverse, h, inner_smul_right]
      simp only [sub_eq_add_neg, add_comm]

/-- Every nonzero vector is cyclic for the actual joint Weyl representation. -/
theorem joint_displacement_orbit_total (psi : FockSpace (ℕ × ℕ)) (hpsi : psi ≠ 0) :
    (Submodule.span ℂ (Set.range (fun p : ℂ × ℂ =>
      jointDisplacement p.1 p.2 psi))).topologicalClosure = ⊤ := by
  let K := Submodule.span ℂ (Set.range (fun p : ℂ × ℂ => jointDisplacement p.1 p.2 psi))
  have ho : Kᗮ = ⊥ := by
    apply le_antisymm
    · intro x hx
      change x = 0
      have hz : rankOneOp psi x = 0 := by
        apply eq_zero_of_joint_weyl_characteristic
        intro xi zeta
        change boundedPairing (fockTensorOperator (weyl xi) (weyl zeta)) (rankOneOp psi x) = 0
        rw [trace_pairing_rank_one_image]
        exact Submodule.inner_left_of_mem_orthogonal
          (Submodule.subset_span (Set.mem_range_self (weylAmplitude xi, weylAmplitude zeta))) hx
      have hn := congrArg norm hz
      simp only [rankOneOp_norm, norm_zero] at hn
      exact norm_eq_zero.mp ((mul_eq_zero.mp hn).resolve_left (norm_ne_zero_iff.mpr hpsi))
    · exact bot_le
  change K.topologicalClosure = ⊤
  rw [← Submodule.orthogonal_orthogonal_eq_closure, ho, Submodule.bot_orthogonal_eq_top]

end Inflation.Bosonic

import Inflation.Bosonic.TwoModeGateWords

/-! A constructed implementer for EVERY original real two-mode symplectic matrix.
The proof assembles a finite word after a proved three-chart choice. -/
noncomputable section
set_option autoImplicit false
namespace Inflation.Bosonic
open Inflation.Sp4

/-- Original interleaved matrix and original symplecticity are the only inputs. -/
 theorem exists_original_two_mode_implementer (S : JointPhaseMatrix)
    (hS : S*omega4*S.transpose=omega4) :
    ∃ U : JointFockUnitary, ImplementsJoint U S := by
  obtain ⟨t,A,P,Q,ht,hA,hP,hQ,he⟩ := original_finite_factorization S hS
  rw [he]
  exact actual_word_mul _ _
    (actual_word_mul _ _
      (actual_word_mul _ _ (actual_lower_word P hP) (actual_linear_word A hA))
      (actual_upper_word Q hQ))
    (actual_lower_word _ (by simp))

/-- Pointwise selection of a proved finite actual Hilbert word.
No global continuity or selected-word multiplication rule is asserted. -/
 def symplecticTwoUnitary (S : JointPhaseMatrix) (hS : S*omega4*S.transpose=omega4) : JointFockUnitary :=
  (exists_original_two_mode_implementer S hS).choose

 theorem symplectic_two_implements (S : JointPhaseMatrix) (hS : S*omega4*S.transpose=omega4) :
    ImplementsJoint (symplecticTwoUnitary S hS) S :=
  (exists_original_two_mode_implementer S hS).choose_spec

/-- Unrestricted original Weyl action on EVERY Fock vector. -/
 theorem original_two_mode_weyl (S : JointPhaseMatrix) (hS : S*omega4*S.transpose=omega4)
    (a : JointQuadratureDirection) (x : FockSpace (ℕ × ℕ)) :
    jointWeyl a (symplecticTwoUnitary S hS x)=
      symplecticTwoUnitary S hS (jointWeyl (jointWeylPullback S a) x) :=
  symplectic_two_implements S hS a x

end Inflation.Bosonic

import Inflation.Bosonic.SqueezingWeyl
import Inflation.Bosonic.WeylAffineTransport

/-! The original constructed two-mode squeezer implements its real symplectic
matrix on all original common-domain vectors, including zero squeezing. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace

def squeezingSymplectic (lam : ℝ) (i j : TwoModeQuadratureIndex) : ℝ :=
  if i.1 = j.1 then (if i.2 = j.2 then squeezingScale lam else 0)
  else if i.2 = j.2 then squeezingScale lam * lam * (if i.2 = 0 then 1 else -1) else 0

lemma squeezing_weyl_amplitude_pullback (lam : ℝ) (a : JointQuadratureDirection) :
    (jointWeylAmplitude (jointWeylPullback (squeezingSymplectic lam) a) 0,
     jointWeylAmplitude (jointWeylPullback (squeezingSymplectic lam) a) 1) =
      squeezingAmplitude (squeezingScale lam) (-lam)
        (jointWeylAmplitude a 0, jointWeylAmplitude a 1) := by
  ext <;>
    simp [jointWeylAmplitude, jointWeylPullback, squeezingSymplectic,
      squeezingAmplitude, weylAmplitude, Fintype.sum_prod_type, Fin.sum_univ_two,
      Complex.star_def] <;> ring

/-- The bounded Weyl identity is proved from the already constructed unitary. -/
theorem squeezing_joint_weyl_law (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1)
    (a : JointQuadratureDirection) (x : FockSpace (ℕ × ℕ)) :
    jointWeyl a (twoModeSqueezing lam h0 h1 x) =
      twoModeSqueezing lam h0 h1 (jointWeyl (jointWeylPullback (squeezingSymplectic lam) a) x) := by
  let p := (jointWeylAmplitude a 0, jointWeylAmplitude a 1)
  have ht := two_mode_squeezing_intertwines lam h0 h1
    (squeezingAmplitude (squeezingScale lam) (-lam) p)
  rw [squeezing_amplitude_inverse_right _ _ (squeezing_scale_identity lam h0 h1)] at ht
  have he := congrArg (fun T : FockOperator (ℕ × ℕ) => T x) ht
  have ha := squeezing_weyl_amplitude_pullback lam a
  have hleft := congrArg Prod.fst ha
  have hright := congrArg Prod.snd ha
  simp only [Prod.fst, Prod.snd] at hleft hright
  simpa only [jointWeyl, hleft, hright, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry, p] using he.symm

/-- Exact original coefficient-graph action, with no new generator premise. -/
theorem squeezing_quadrature_graph (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam < 1)
    (x : FockSpace (ℕ × ℕ)) (R : TwoModeQuadratureIndex → FockSpace (ℕ × ℕ))
    (hR : ∀ i, HasQuadratureImage i x (R i)) (i : TwoModeQuadratureIndex) :
    HasQuadratureImage i (twoModeSqueezing lam h0 h1 x)
      (twoModeSqueezing lam h0 h1 (∑ j, (squeezingSymplectic lam i j : ℂ) • R j)) := by
  have h := unitary_graph_action_of_weyl_intertwining (twoModeSqueezing lam h0 h1)
    (squeezingSymplectic lam) (fun _ => 0)
    (by simpa only [mul_zero, Finset.sum_const_zero, Complex.ofReal_zero,
      Complex.exp_zero, one_smul] using squeezing_joint_weyl_law lam h0 h1) x R hR i
  simpa only [Complex.ofReal_zero, zero_smul, add_zero] using h

end Inflation.Bosonic

import Inflation.Bosonic.JointDisplacement
import Inflation.Bosonic.WeylQuadratureCore
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The same two-mode Weyl operators along real directions. Continuity is
strong continuity on every Fock vector. The derivative on coherent products
is a Hilbert-norm derivative on both modes simultaneously. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace

/-- Continuous real bilinear tensor insertion in the original coefficient space. -/
def fockProductRealBilinear {ι κ : Type*} :
    FockSpace ι →L[ℝ] FockSpace κ →L[ℝ] FockSpace (ι × κ) :=
  LinearMap.mkContinuous₂
    ({ toFun := fun x => ((fockLeftEmbed x).restrictScalars ℝ).toLinearMap
       map_add' := by
         intro x y
         apply LinearMap.ext
         intro z
         exact (fockRightEmbed z).map_add x y
       map_smul' := by
         intro c x
         apply LinearMap.ext
         intro z
         exact ((fockRightEmbed z).restrictScalars ℝ).map_smul c x } :
      FockSpace ι →ₗ[ℝ] FockSpace κ →ₗ[ℝ] FockSpace (ι × κ))
    1 (by intro x y; change ‖fockProduct x y‖ ≤ 1 * ‖x‖ * ‖y‖; simp)

@[simp] lemma fock_product_real_bilinear_apply {ι κ : Type*}
    (x : FockSpace ι) (y : FockSpace κ) :
    fockProductRealBilinear x y = fockProduct x y := rfl

lemma joint_displacement_strongly_continuous (x : FockSpace (ℕ × ℕ)) :
    Continuous (fun p : ℂ × ℂ => jointDisplacement p.1 p.2 x) := by
  have heq : Equicontinuous (fun p : ℂ × ℂ =>
      (jointDisplacement p.1 p.2 : FockSpace (ℕ × ℕ) → FockSpace (ℕ × ℕ))) := by
    apply Metric.equicontinuous_of_continuity_modulus (fun r : ℝ => r) tendsto_id
    intro y z p
    simp only [dist_eq_norm, ← map_sub, joint_displacement_norm, le_refl]
  have hcoh (q : ℂ × ℂ) : Continuous (fun p : ℂ × ℂ =>
      jointDisplacement p.1 p.2 (jointExponential q)) := by
    rcases q with ⟨u, v⟩
    simp only [joint_displacement_exponential]
    have hc : Continuous (fun p : ℂ × ℂ =>
        displacementMultiplier p.1 u * displacementMultiplier p.2 v) := by
      unfold displacementMultiplier
      fun_prop
    have hv : Continuous (fun p : ℂ × ℂ => jointExponential (u + p.1, v + p.2)) :=
      joint_exponential_continuous.comp
        ((continuous_const.add continuous_fst).prodMk (continuous_const.add continuous_snd))
    exact Continuous.smul (M := ℂ) hc hv
  have hsyn (a : (ℂ × ℂ) →₀ ℂ) : Continuous (fun p : ℂ × ℂ =>
      jointDisplacement p.1 p.2 (jointExponentialSynthesis a)) := by
    simp only [jointExponentialSynthesis, Finsupp.linearCombination_apply,
      Finsupp.sum, map_sum, map_smul]
    apply continuous_finsetSum
    intro q _
    exact (continuous_const : Continuous (fun _ : ℂ × ℂ => a q)).smul (hcoh q)
  apply continuous_iff_continuousAt.mpr
  intro p
  refine joint_exponential_synthesis_dense.induction_on x
    (heq.isClosed_setOfPred_tendsto (jointDisplacement p.1 p.2).continuous) ?_
  intro a
  exact (hsyn a).continuousAt

abbrev JointQuadratureDirection := (Fin 2 × Fin 2) → ℝ

def jointWeylAmplitude (a : JointQuadratureDirection) (s : Fin 2) : ℂ :=
  weylAmplitude (WithLp.toLp 2 (fun k : Fin 2 => a (s, k)))

def jointWeyl (a : JointQuadratureDirection) : FockOperator (ℕ × ℕ) :=
  jointDisplacement (jointWeylAmplitude a 0) (jointWeylAmplitude a 1)

lemma joint_weyl_amplitude_smul (a : JointQuadratureDirection) (t : ℝ) (s : Fin 2) :
    jointWeylAmplitude (t • a) s = (t : ℂ) * jointWeylAmplitude a s := by
  exact weyl_amplitude_real_smul t (WithLp.toLp 2 (fun k => a (s, k)))

@[simp] lemma joint_weyl_zero :
    jointWeyl 0 = ContinuousLinearMap.id ℂ (FockSpace (ℕ × ℕ)) := by
  simp [jointWeyl, jointWeylAmplitude, weylAmplitude]

lemma joint_weyl_strongly_continuous (a : JointQuadratureDirection)
    (x : FockSpace (ℕ × ℕ)) : Continuous (fun t : ℝ => jointWeyl (t • a) x) := by
  simp only [jointWeyl, joint_weyl_amplitude_smul]
  have h0 : Continuous (fun t : ℝ => (t : ℂ) * jointWeylAmplitude a 0) :=
    Complex.continuous_ofReal.mul continuous_const
  have h1 : Continuous (fun t : ℝ => (t : ℂ) * jointWeylAmplitude a 1) :=
    Complex.continuous_ofReal.mul continuous_const
  simpa only [Function.comp_def] using
    (joint_displacement_strongly_continuous x).comp (h0.prodMk h1)

lemma joint_weyl_flow_add (a : JointQuadratureDirection) (s t : ℝ) :
    (jointWeyl (s • a)).comp (jointWeyl (t • a)) = jointWeyl ((s + t) • a) := by
  apply joint_operator_ext_exponential
  rintro ⟨z, w⟩
  have hl := congrArg (fun A : FockOperator ℕ => A (exponentialVector z))
    (displacement_real_line_comp (jointWeylAmplitude a 0) s t)
  have hr := congrArg (fun A : FockOperator ℕ => A (exponentialVector w))
    (displacement_real_line_comp (jointWeylAmplitude a 1) s t)
  simp only [jointWeyl, jointDisplacement, joint_weyl_amplitude_smul,
    ContinuousLinearMap.comp_apply, jointExponential, fock_tensor_product] at *
  rw [hl, hr]

lemma joint_weyl_flow_norm (a : JointQuadratureDirection) (t : ℝ)
    (x : FockSpace (ℕ × ℕ)) : ‖jointWeyl (t • a) x‖ = ‖x‖ :=
  joint_displacement_norm _ _ x

lemma joint_weyl_flow_inner (a : JointQuadratureDirection) (t : ℝ)
    (x y : FockSpace (ℕ × ℕ)) :
    inner ℂ (jointWeyl (t • a) x) (jointWeyl (t • a) y) = inner ℂ x y :=
  joint_displacement_inner _ _ x y

lemma joint_weyl_flow_pairing (a : JointQuadratureDirection) (t : ℝ)
    (x y : FockSpace (ℕ × ℕ)) :
    inner ℂ x (jointWeyl (t • a) y) = inner ℂ (jointWeyl ((-t) • a) x) y := by
  have hi : jointWeyl ((-t) • a) (jointWeyl (t • a) y) = y := by
    have h := congrArg (fun A : FockOperator (ℕ × ℕ) => A y) (joint_weyl_flow_add a (-t) t)
    simpa using h
  rw [← joint_weyl_flow_inner a (-t) x (jointWeyl (t • a) y), hi]

lemma exponential_displacement_right_product_image (a z w : ℂ) :
    fockProduct (exponentialVector z) (exponentialDisplacementImage a w) =
      a • exponentialProductCreation 1 z w -
        star a • exponentialProductAnnihilation 1 z w := by
  change fockLeftEmbed (exponentialVector z) (exponentialDisplacementImage a w) = _
  simp only [exponentialDisplacementImage, map_sub, map_smul,
    fock_left_embed_apply, exponentialProductCreation, exponentialProductAnnihilation,
    exponentialProduct, show (1 : Fin 2) ≠ 0 by decide, if_false, mul_smul]

/-- Simultaneous real-direction strong derivative, using the original four
quadrature images and the manuscript's positive i sign. -/
theorem joint_weyl_exponential_generator (a : JointQuadratureDirection) (z w : ℂ) :
    HasDerivAt (fun t : ℝ => jointWeyl (t • a) (exponentialProduct z w))
      (Complex.I • ∑ i, (a i : ℂ) • exponentialProductQuadrature i z w) 0 := by
  have h := (fockProductRealBilinear : FockSpace ℕ →L[ℝ]
    FockSpace ℕ →L[ℝ] FockSpace (ℕ × ℕ)).hasDerivAt_of_bilinear
      (fun _ => exponential_displacement_generator (jointWeylAmplitude a 0) z)
      (fun _ => exponential_displacement_generator (jointWeylAmplitude a 1) w)
  simp only [fock_product_real_bilinear_apply, Complex.ofReal_zero, zero_mul,
    displacement_zero, ContinuousLinearMap.id_apply,
    exponential_displacement_product_image, exponential_displacement_right_product_image] at h
  rw [show jointWeylAmplitude a 0 = weylAmplitude (WithLp.toLp 2 (fun k => a (0,k))) from rfl,
    show jointWeylAmplitude a 1 = weylAmplitude (WithLp.toLp 2 (fun k => a (1,k))) from rfl,
    weyl_generator_qp_algebra, weyl_generator_qp_algebra] at h
  convert! h using 1
  · funext t
    simp only [jointWeyl, jointDisplacement, joint_weyl_amplitude_smul,
      exponentialProduct, fock_tensor_product]
    rfl
  · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, exponentialProductQuadrature,
      ite_true, show (1 : Fin 2) ≠ 0 by decide, if_false, WithLp.ofLp_toLp]
    simp only [smul_add]
    abel

end Inflation.Bosonic

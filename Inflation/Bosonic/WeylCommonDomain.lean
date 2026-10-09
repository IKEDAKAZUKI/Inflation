import Inflation.Bosonic.CommonQuadraturePairing
import Inflation.Bosonic.JointWeylFlow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Strong Weyl derivatives on the original common quadrature domain.
The argument integrates scalar pairings against actual coherent products,
then uses their proved Hilbert-space totality. It requires no assertion
that Hilbert density alone implies density in a graph norm. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace MeasureTheory

lemma joint_exponential_inner_ext {x y : FockSpace (ℕ × ℕ)}
    (h : ∀ z w : ℂ, inner ℂ (exponentialProduct z w) x =
      inner ℂ (exponentialProduct z w) y) : x = y := by
  apply ext_inner_left ℂ
  intro v
  refine joint_exponential_synthesis_dense.induction_on v
    (isClosed_eq (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const)) ?_
  intro f
  simp only [jointExponentialSynthesis, Finsupp.linearCombination_apply,
    Finsupp.sum, sum_inner, inner_smul_left]
  apply Finset.sum_congr rfl
  intro p _
  exact congrArg (fun t => star (f p) * t) (h p.1 p.2)

lemma joint_weyl_coherent_orbit_derivative (a : JointQuadratureDirection)
    (z w : ℂ) (s : ℝ) :
    ∃ R : (Fin 2 × Fin 2) → FockSpace (ℕ × ℕ),
      (∀ i, HasQuadratureImage i (jointWeyl (s • a) (exponentialProduct z w)) (R i)) ∧
      HasDerivAt (fun t : ℝ => jointWeyl (t • a) (exponentialProduct z w))
        (Complex.I • ∑ i, (a i : ℂ) • R i) s := by
  let A := jointWeylAmplitude (s • a) 0
  let B := jointWeylAmplitude (s • a) 1
  let c := displacementMultiplier A z * displacementMultiplier B w
  let R : (Fin 2 × Fin 2) → FockSpace (ℕ × ℕ) := fun i => c • exponentialProductQuadrature i (z + A) (w + B)
  have hv : jointWeyl (s • a) (exponentialProduct z w) =
      c • exponentialProduct (z + A) (w + B) :=
    joint_displacement_exponential A B z w
  refine ⟨R, ?_, ?_⟩
  · intro i
    rw [hv]
    exact quadrature_image_smul i c (exponential_product_quadrature i _ _)
  · have h0 : HasDerivAt (fun u : ℝ =>
        jointWeyl (u • a) (jointWeyl (s • a) (exponentialProduct z w)))
        (Complex.I • ∑ i, (a i : ℂ) • R i) 0 := by
      have hd := (joint_weyl_exponential_generator a (z + A) (w + B)).const_smul c
      convert! hd using 1
      · funext u
        simp only [hv, map_smul, Pi.smul_apply]
      · simp only [R, Finset.smul_sum, smul_smul]
        congr 1
        funext i
        congr 1
        ring
    have hs := h0.scomp_of_eq s ((hasDerivAt_id s).sub_const s) (by simp)
    convert! hs using 1
    · funext t
      have h := congrArg (fun U : FockOperator (ℕ × ℕ) =>
        U (exponentialProduct z w)) (joint_weyl_flow_add a (t - s) s)
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_apply, sub_add_cancel] using h.symm
    · simp

/-- Weak differentiation is established using actual graph symmetry and a
coherent orbit that remains in the common quadrature domain. -/
lemma joint_weyl_common_weak_derivative
    (a : JointQuadratureDirection) (x : FockSpace (ℕ × ℕ))
    (X : (Fin 2 × Fin 2) → FockSpace (ℕ × ℕ))
    (hX : ∀ i, HasQuadratureImage i x (X i)) (z w : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => inner ℂ (exponentialProduct z w) (jointWeyl (s • a) x))
      (inner ℂ (exponentialProduct z w)
        (Complex.I • jointWeyl (t • a) (∑ i, (a i : ℂ) • X i))) t := by
  obtain ⟨R, hR, hder⟩ := joint_weyl_coherent_orbit_derivative a z w (-t)
  have hn := hder.scomp t (hasDerivAt_id t).neg
  have hh := hn.inner ℂ (hasDerivAt_const t x)
  have hp := common_quadrature_combination_pairing R X hR hX a
  have he : inner ℂ (∑ i, (a i : ℂ) • R i) x =
      inner ℂ (exponentialProduct z w) (jointWeyl (t • a) (∑ i, (a i : ℂ) • X i)) := by
    rw [hp, ← joint_weyl_flow_pairing]
  simpa only [Function.comp_def, joint_weyl_flow_pairing, neg_smul, one_smul,
    inner_zero_right, zero_add, inner_neg_left, inner_smul_left,
    Complex.conj_I, neg_mul, neg_neg, he, inner_smul_right] using hh

/-- Actual vector Duhamel identity. Only first-quadrature graph membership
is assumed. The integral is a Hilbert-valued Bochner integral. -/
theorem joint_weyl_common_duhamel
    (a : JointQuadratureDirection) (x : FockSpace (ℕ × ℕ))
    (X : (Fin 2 × Fin 2) → FockSpace (ℕ × ℕ))
    (hX : ∀ i, HasQuadratureImage i x (X i)) (t : ℝ) :
    jointWeyl (t • a) x - x =
      ∫ s in (0 : ℝ)..t, Complex.I • jointWeyl (s • a) (∑ i, (a i : ℂ) • X i) := by
  let f : ℝ → FockSpace (ℕ × ℕ) :=
    fun s => Complex.I • jointWeyl (s • a) (∑ i, (a i : ℂ) • X i)
  have hc : Continuous f := Continuous.smul (M := ℂ)
    (continuous_const : Continuous (fun _ : ℝ => Complex.I))
    (joint_weyl_strongly_continuous a (∑ i, (a i : ℂ) • X i))
  have hi : IntervalIntegrable f volume 0 t := hc.intervalIntegrable 0 t
  apply joint_exponential_inner_ext
  intro z w
  have hs := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => joint_weyl_common_weak_derivative a x X hX z w s)
    ((continuous_const.inner hc).intervalIntegrable 0 t)
  have hm := (innerSL ℂ (exponentialProduct z w)).intervalIntegral_comp_comm hi
  change inner ℂ (exponentialProduct z w) (jointWeyl (t • a) x - x) =
    inner ℂ (exponentialProduct z w) (∫ s in (0 : ℝ)..t, f s)
  simp only [innerSL_apply_apply] at hm
  rw [← hm]
  simpa only [inner_sub_right, zero_smul, joint_weyl_zero,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, f] using hs.symm

/-- Hilbert-norm derivative on the entire original common quadrature domain. -/
theorem joint_weyl_common_generator
    (a : JointQuadratureDirection) (x : FockSpace (ℕ × ℕ))
    (X : (Fin 2 × Fin 2) → FockSpace (ℕ × ℕ))
    (hX : ∀ i, HasQuadratureImage i x (X i)) :
    HasDerivAt (fun t : ℝ => jointWeyl (t • a) x)
      (Complex.I • ∑ i, (a i : ℂ) • X i) 0 := by
  let f : ℝ → FockSpace (ℕ × ℕ) :=
    fun s => Complex.I • jointWeyl (s • a) (∑ i, (a i : ℂ) • X i)
  have hc : Continuous f := Continuous.smul (M := ℂ)
    (continuous_const : Continuous (fun _ : ℝ => Complex.I))
    (joint_weyl_strongly_continuous a (∑ i, (a i : ℂ) • X i))
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he : (fun t : ℝ => jointWeyl (t • a) x) =
      fun t => (∫ s in (0 : ℝ)..t, f s) + x := by
    funext t
    exact (sub_eq_iff_eq_add).mp (joint_weyl_common_duhamel a x X hX t)
  rw [he]
  simpa only [f, zero_smul, joint_weyl_zero, ContinuousLinearMap.id_apply] using
    hd.add_const x

end Inflation.Bosonic

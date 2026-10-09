import Inflation.Bosonic.DisplacementGenerator
import Inflation.Bosonic.ExponentialQuadratures
import Inflation.Bosonic.FockAmplification
import Inflation.Bosonic.Weyl

/-! Strong infinitesimal identification of the actual Weyl operators with the
original unbounded quadrature coefficient graphs on a Hilbert-dense test family.
This asserts neither graph-norm core density nor equality of maximal closed/self-adjoint operator domains.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open InnerProductSpace

lemma fock_slice_product_vector {ι κ : Type*} (e : κ) (x : FockSpace ι) (y : FockSpace κ) :
    fockSlice e (fockProduct x y) = y e • x := by
  apply lp.ext
  funext i
  simp only [fock_slice_apply, fock_product_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- The original amplification acts on the SAME coefficient tensor product. -/
theorem fock_amplify_product_vector {ι κ : Type*} (A : FockOperator ι)
    (x : FockSpace ι) (y : FockSpace κ) :
    fockAmplifyOperator A (fockProduct x y) = fockProduct (A x) y := by
  apply lp.ext
  funext p
  rcases p with ⟨i,e⟩
  rw [fock_amplify_apply, fock_slice_product_vector, map_smul]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, fock_product_apply]
  ring

/-- A real strong derivative transported by a bounded tensor insertion. -/
theorem exponential_product_displacement_generator (α z w : ℂ) :
    HasDerivAt (fun t : ℝ => fockAmplifyOperator (displacement ((t : ℂ)*α))
      (exponentialProduct z w))
      (fockProduct (exponentialDisplacementImage α z) (exponentialVector w)) 0 := by
  have h := ((fockRightEmbed (exponentialVector w)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) (exponential_displacement_generator α z)
  convert! h using 1
  funext t
  change fockAmplifyOperator (displacement ((t : ℂ)*α))
    (fockProduct (exponentialVector z) (exponentialVector w)) =
    fockProduct (displacement ((t : ℂ)*α) (exponentialVector z)) (exponentialVector w)
  exact fock_amplify_product_vector _ _ _

lemma exponential_displacement_product_image (α z w : ℂ) :
    fockProduct (exponentialDisplacementImage α z) (exponentialVector w) =
      α • exponentialProductCreation 0 z w - star α • exponentialProductAnnihilation 0 z w := by
  change fockRightEmbed (exponentialVector w) (exponentialDisplacementImage α z) = _
  simp only [exponentialDisplacementImage, map_sub, map_smul,
    fock_right_embed_apply, exponentialProductCreation, exponentialProductAnnihilation,
    exponentialProduct, if_true, mul_smul]

lemma weyl_amplitude_qp (ξ : WeylSpace) :
    weylAmplitude ξ = (-(ξ 1 : ℂ) + Complex.I*(ξ 0 : ℂ)) *
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    field_simp
    nlinarith
  have hcc : (Real.sqrt 2 : ℂ)⁻¹ = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
    exact_mod_cast hc
  unfold weylAmplitude
  push_cast
  simp only [div_eq_mul_inv, hcc]
  push_cast
  ring

/-- The sign and 1/sqrt(2) normalization of the manuscript generator. -/
lemma weyl_generator_qp_algebra (ξ : WeylSpace) (a c : FockSpace (ℕ × ℕ)) :
    weylAmplitude ξ • c - star (weylAmplitude ξ) • a =
      Complex.I • ((ξ 0 : ℂ) • (((Real.sqrt 2 / 2 : ℝ) : ℂ) • (a+c)) +
        (ξ 1 : ℂ) • ((Complex.I*((Real.sqrt 2 / 2 : ℝ) : ℂ)) • (c-a))) := by
  rw [weyl_amplitude_qp]
  apply lp.ext
  funext p
  simp only [lp.coeFn_smul, lp.coeFn_sub, lp.coeFn_add,
    Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, star_mul, star_add,
    star_neg, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Literal Hilbert-norm derivative of the SAME Weyl amplification, with image
expressed through the EXISTING q/p graphs. It includes zero direction/amplitudes. -/
theorem exponential_product_weyl_generator (ξ : WeylSpace) (z w : ℂ) :
    HasDerivAt (fun t : ℝ => fockAmplifyOperator (weyl (t • ξ)) (exponentialProduct z w))
      (Complex.I • ((ξ 0 : ℂ) • exponentialProductQuadrature (0,0) z w +
        (ξ 1 : ℂ) • exponentialProductQuadrature (0,1) z w)) 0 := by
  have h := exponential_product_displacement_generator (weylAmplitude ξ) z w
  simp only [exponential_displacement_product_image] at h
  rw [weyl_generator_qp_algebra] at h
  simpa [weyl, weyl_amplitude_real_smul, exponentialProductQuadrature] using! h

/-- Simultaneous existence of the original quadrature images and their strong
Weyl derivative is returned, rather than assumed. -/
theorem original_quadrature_weyl_core (ξ : WeylSpace) (z w : ℂ) :
    ∃ R : Fin 2 × Fin 2 → FockSpace (ℕ × ℕ),
      (∀ i, HasQuadratureImage i (exponentialProduct z w) (R i)) ∧
      HasDerivAt (fun t : ℝ => fockAmplifyOperator (weyl (t • ξ)) (exponentialProduct z w))
        (Complex.I • ((ξ 0 : ℂ) • R (0,0) + (ξ 1 : ℂ) • R (0,1))) 0 := by
  exact ⟨fun i => exponentialProductQuadrature i z w,
    fun i => exponential_product_quadrature i z w,
    exponential_product_weyl_generator ξ z w⟩

end Inflation.Bosonic

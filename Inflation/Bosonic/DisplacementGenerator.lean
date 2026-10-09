import Inflation.Bosonic.ExponentialLadder
import Mathlib.Analysis.Complex.RealDeriv

/-! Strong infinitesimal action of the SAME constructed displacement.

The domain below is defined by an actual Hilbert-norm derivative.  Its density
is proved from explicit exponential vectors.  No bounded generator, unproved
exponentiation of a weak CCR, or operator-norm continuity is asserted.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace

/-- An actual strong-derivative graph for the one-parameter unitary group. -/
def HasDisplacementGeneratorImage (α : ℂ) (x y : FockSpace ℕ) : Prop :=
  HasDerivAt (fun t : ℝ => displacement ((t : ℂ)*α) x) y 0

/-- The explicit l2 generator image on every exponential vector. -/
def exponentialDisplacementImage (α z : ℂ) : FockSpace ℕ :=
  α • exponentialDerivative z - (star α*z) • exponentialVector z

lemma displacement_multiplier_real_line (α z : ℂ) (t : ℝ) :
    displacementMultiplier ((t : ℂ)*α) z =
      Complex.exp (-((t : ℂ)^2*(star α*α)/2) - (t : ℂ)*(star α*z)) := by
  simp only [displacementMultiplier, star_mul, Complex.star_def, Complex.conj_ofReal]
  congr 1
  ring

/-- Strong differentiation is proved before identifying the ladder coefficients. -/
theorem exponential_displacement_generator (α z : ℂ) :
    HasDisplacementGeneratorImage α (exponentialVector z)
      (exponentialDisplacementImage α z) := by
  have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) 0 :=
    Complex.ofRealCLM.hasDerivAt
  have hs : HasDerivAt
      (fun t : ℝ => Complex.exp (-((t : ℂ)^2*(star α*α)/2) - (t : ℂ)*(star α*z)))
      (-(star α*z)) 0 := by
    simpa using (((((ht.pow 2).mul_const (star α*α)).div_const 2).neg).sub
      (ht.mul_const (star α*z))).cexp
  have he := (exponential_vector_hasDerivAt z).scomp_of_eq (0 : ℝ)
    ((ht.mul_const α).const_add z) (by simp)
  have hprod := hs.smul he
  unfold HasDisplacementGeneratorImage
  convert! hprod using 1
  · funext t
    simp only [displacement_exponential, displacedExponential,
      displacement_multiplier_real_line, Function.comp_def]
    rfl
  · simp [exponentialDisplacementImage, sub_eq_add_neg, neg_smul]

/-- Collinear displacements form an ordinary, not merely projective, group. -/
theorem displacement_real_line_comp (α : ℂ) (s t : ℝ) :
    (displacement ((s : ℂ)*α)).comp (displacement ((t : ℂ)*α)) =
      displacement (((s+t : ℝ) : ℂ)*α) := by
  rw [displacement_comp]
  have hp : displacementPhase ((s : ℂ)*α) ((t : ℂ)*α) = 1 := by
    unfold displacementPhase
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
    have he : (↑s * α * (star α * ↑t) - star α * ↑s * (↑t * α))/2 = (0 : ℂ) := by ring
    simpa only [Complex.star_def, Complex.exp_zero] using congrArg Complex.exp he
  rw [hp, one_smul, Complex.ofReal_add, add_mul]

/-- A strong generator image is unique; no selected image is an extra premise. -/
theorem displacement_generator_image_unique (α : ℂ) {x y z : FockSpace ℕ}
    (hy : HasDisplacementGeneratorImage α x y)
    (hz : HasDisplacementGeneratorImage α x z) : y = z := hy.unique hz

/-- Once a strong derivative exists at zero, the group law gives it at every
real time, for that SAME vector and SAME displacement. -/
theorem displacement_generator_all_times (α : ℂ) {x y : FockSpace ℕ}
    (h : HasDisplacementGeneratorImage α x y) (s : ℝ) :
    HasDerivAt (fun t : ℝ => displacement ((t : ℂ)*α) x)
      (displacement ((s : ℂ)*α) y) s := by
  have hd := ((displacement ((s : ℂ)*α)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) h
  have hshift : HasDerivAt (fun t : ℝ => displacement (((s+t : ℝ) : ℂ)*α) x)
      (displacement ((s : ℂ)*α) y) 0 := by
    convert! hd using 1
    funext t
    exact congrArg (fun A : FockOperator ℕ => A x) (displacement_real_line_comp α s t).symm
  have hback := hshift.scomp_of_eq s ((hasDerivAt_id s).sub_const s) (by simp)
  simpa [Function.comp_def] using hback

/-- The actual derivative domain is a complex linear subspace. -/
def displacementGeneratorDomain (α : ℂ) : Submodule ℂ (FockSpace ℕ) where
  carrier := {x | ∃ y, HasDisplacementGeneratorImage α x y}
  zero_mem' := by
    refine ⟨0, ?_⟩
    unfold HasDisplacementGeneratorImage
    simpa only [map_zero] using hasDerivAt_const (0 : ℝ) (0 : FockSpace ℕ)
  add_mem' := by
    rintro x y ⟨gx, hx⟩ ⟨gy, hy⟩
    refine ⟨gx+gy, ?_⟩
    unfold HasDisplacementGeneratorImage at *
    simpa only [map_add] using! hx.add hy
  smul_mem' := by
    rintro c x ⟨gx, hx⟩
    refine ⟨c • gx, ?_⟩
    unfold HasDisplacementGeneratorImage at *
    simpa only [map_smul] using! hx.const_smul c

/-- Density is derived from the original coefficient exponential family. -/
theorem displacement_generator_domain_dense (α : ℂ) :
    (displacementGeneratorDomain α).topologicalClosure = ⊤ := by
  apply top_unique
  rw [← exponential_vector_total]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨z, rfl⟩
  exact ⟨exponentialDisplacementImage α z, exponential_displacement_generator α z⟩

end Inflation.Bosonic

import Inflation.Gaussian.ConstructedCovariance
import Inflation.Symplectic.NormalizedUniqueness

namespace Inflation
open Filter Topology Set
open scoped Matrix.Norms.L2Operator ComplexOrder

abbrev PositiveModes := Matrix Phase Mode ℂ

def positiveFrequencyColumns : PositiveModes := fun i j =>
  if i.1 = j then (if i.2 = 0 then 1 else -Complex.I) else 0
noncomputable def positiveFrequencyFrame : PositiveModes :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • positiveFrequencyColumns
noncomputable def modeCovariance (M : PositiveModes) : Mat4 :=
  fun i j => ((M * M.conjTranspose) i j).re

/-- Mode-first realification: the imaginary columns have the physical minus sign. -/
noncomputable def modeRealification (M : PositiveModes) : Mat4 := fun i j =>
  if j.2 = 0 then Real.sqrt 2 * (M i j.1).re
  else -Real.sqrt 2 * (M i j.1).im

lemma sqrt_two_ne_zero : Real.sqrt (2 : ℝ) ≠ 0 := by positivity

/-- Real coefficients act on the realified modes without changing column order. -/
theorem modeRealification_mul (A : Mat4) (M : PositiveModes) :
    modeRealification (complexify4 A * M) = A * modeRealification M := by
  ext i j
  rcases j with ⟨m,q⟩
  fin_cases q <;>
    simp [modeRealification, complexify4, Matrix.mul_apply, Finset.mul_sum,
      mul_assoc, mul_left_comm]

theorem modeRealification_frame : modeRealification positiveFrequencyFrame = 1 := by
  ext i j
  rcases i with ⟨im,iq⟩; rcases j with ⟨jm,jq⟩
  fin_cases im <;> fin_cases iq <;> fin_cases jm <;> fin_cases jq <;>
    simp [modeRealification, positiveFrequencyFrame, positiveFrequencyColumns,
      Matrix.one_apply, sqrt_two_ne_zero] <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

/-- Reconstruction is a genuine inverse, not a restricted Gaussian identity. -/
theorem modes_reconstruct (M : PositiveModes) :
    complexify4 (modeRealification M) * positiveFrequencyFrame = M := by
  ext i j
  fin_cases j <;> apply Complex.ext <;>
    simp [modeRealification, positiveFrequencyFrame, positiveFrequencyColumns,
      complexify4, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    field_simp [sqrt_two_ne_zero] <;> ring_nf <;> simp [Real.sq_sqrt] <;> ring

theorem modeRealification_of_real (A : Mat4) :
    modeRealification (complexify4 A * positiveFrequencyFrame) = A := by
  rw [modeRealification_mul, modeRealification_frame, mul_one]

noncomputable def modeRealificationCLM : PositiveModes →L[ℝ] Mat4 where
  toFun := modeRealification
  map_add' M N := by
    ext i j; rcases j with ⟨m,q⟩; fin_cases q <;> simp [modeRealification, mul_add]
  map_smul' r M := by
    ext i j; rcases j with ⟨m,q⟩; fin_cases q <;> simp [modeRealification] <;> ring
  cont := by
    unfold modeRealification
    apply continuous_pi; intro i
    apply continuous_pi; intro j
    split_ifs <;> fun_prop

noncomputable def modesOfRealCLM : Mat4 →L[ℝ] PositiveModes where
  toFun A := complexify4 A * positiveFrequencyFrame
  map_add' A B := by ext i j; simp [complexify4, Matrix.mul_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r A := by
    rw [complexify4_smul, Matrix.smul_mul]
    rfl
  cont := by unfold complexify4; fun_prop

@[simp] theorem modeRealificationCLM_apply (M : PositiveModes) :
    modeRealificationCLM M = modeRealification M := rfl
@[simp] theorem modesOfRealCLM_apply (A : Mat4) :
    modesOfRealCLM A = complexify4 A * positiveFrequencyFrame := rfl

/-- Independent mode equation and positive-frequency boundary; F and covariance
are deliberately absent from this specification. -/
def PositiveFrequencyBoundary (K : ℝ → Mat4) (a : ℝ) (M : ℝ → PositiveModes) : Prop :=
  (∀ x > a, ∀ i j, HasDerivAt (fun t => M t i j) ((complexify4 (K x) * M x) i j) x) ∧
  Tendsto M atTop (𝓝 positiveFrequencyFrame)

/-- Transport the original complex entry equations to the real 4 by 4 ODE. -/
theorem positiveFrequency_realified {K : ℝ → Mat4} {a : ℝ} {M : ℝ → PositiveModes}
    (hM : PositiveFrequencyBoundary K a M) :
    (∀ x > a, HasDerivAt (fun t => modeRealification (M t))
      (K x * modeRealification (M x)) x) ∧
    Tendsto (fun t => modeRealification (M t)) atTop (𝓝 (1 : Mat4)) := by
  constructor
  · intro x hx
    rw [← modeRealification_mul]
    apply hasDerivAt_pi.mpr; intro i
    apply hasDerivAt_pi.mpr; intro j
    rcases j with ⟨m,q⟩
    fin_cases q
    · exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hM.1 x hx i m)).const_mul _
    · exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hM.1 x hx i m)).const_mul _
  · have ht := (modeRealificationCLM.continuous.tendsto positiveFrequencyFrame).comp hM.2
    simpa only [Function.comp_def, modeRealificationCLM_apply, modeRealification_frame] using ht

/-- Reuses real fundamental uniqueness rather than differentiating F inverse M. -/
theorem positiveFrequency_boundary_unique {F K : ℝ → Mat4} {a : ℝ}
    (hF : ∀ x > a, HasDerivAt F (K x * F x) x)
    (hK : ∀ x > a, (K x).transpose * omega4 + omega4 * K x = 0)
    (htF : Tendsto F atTop (𝓝 (1 : Mat4))) {M : ℝ → PositiveModes}
    (hM : PositiveFrequencyBoundary K a M) :
    ∀ x > a, M x = complexify4 (F x) * positiveFrequencyFrame := by
  obtain ⟨hd,ht⟩ := positiveFrequency_realified hM
  have he := normalized_fundamental_unique hF hd hK htF ht
  intro x hx
  have hsame : F x = modeRealification (M x) := he x (by simpa using hx)
  rw [hsame, modes_reconstruct]

/-- The fixed linear reconstruction transports existence without rectangular
matrix product differentiation. -/
theorem positiveFrequency_boundary_exists {F K : ℝ → Mat4} {a : ℝ}
    (hd : ∀ x > a, HasDerivAt F (K x * F x) x)
    (ht : Tendsto F atTop (𝓝 (1 : Mat4))) :
    PositiveFrequencyBoundary K a (fun x => complexify4 (F x) * positiveFrequencyFrame) := by
  constructor
  · intro x hx
    have hh := modesOfRealCLM.hasFDerivAt.comp_hasDerivAt x (hd x hx)
    have hc : HasDerivAt (fun t => complexify4 (F t) * positiveFrequencyFrame)
        (complexify4 (K x) * (complexify4 (F x) * positiveFrequencyFrame)) x := by
      simpa only [Function.comp_def, modesOfRealCLM_apply, complexify4_mul, Matrix.mul_assoc] using hh
    exact fun i j => hasDerivAt_pi.mp (hasDerivAt_pi.mp hc i) j
  · have hh := (modesOfRealCLM.continuous.tendsto (1 : Mat4)).comp ht
    simpa only [Function.comp_def, modesOfRealCLM_apply, complexify4_one, Matrix.one_mul] using hh

end Inflation

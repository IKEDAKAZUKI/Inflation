import Inflation.Bosonic.UnitaryQuadratureTransport

/-! Transport of the same mixed density under an actual affine quadrature
implementation. The output energy domain is proved before its moment formula. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal BigOperators

abbrev TwoModeQuadratureIndex := Fin 2 × Fin 2

lemma hs_inner_scalar_left {ι κ : Type*} (z : ℂ)
    (A B : FockSpace ι →L[ℂ] FockSpace κ)
    (hA : IsFockHilbertSchmidt A) (hB : IsFockHilbertSchmidt B) :
    fockHSInner (z • A) B = star z * fockHSInner A B := by
  simpa only [fockHSInner, ContinuousLinearMap.smul_apply, inner_smul_left, Complex.star_def] using
    (hs_inner_summable A B hA hB).tsum_mul_left (star z)

def realHSCombination {J : Type*} [Fintype J] {ι κ : Type*}
    (a : J → ℝ) (F : J → FockSpace ι →L[ℂ] FockSpace κ) :=
  ∑ j, (a j : ℂ) • F j

lemma real_hs_combination_hs {J : Type*} [Fintype J] {ι κ : Type*}
    (a : J → ℝ) (F : J → FockSpace ι →L[ℂ] FockSpace κ)
    (hF : ∀ j, IsFockHilbertSchmidt (F j)) :
    IsFockHilbertSchmidt (realHSCombination a F) :=
  hs_finite_sum Finset.univ _ (fun j _ => hs_smul _ _ (hF j))

lemma real_hs_combination_inner {J : Type*} [Fintype J] {ι κ : Type*}
    (A : FockSpace ι →L[ℂ] FockSpace κ) (a : J → ℝ)
    (F : J → FockSpace ι →L[ℂ] FockSpace κ)
    (hA : IsFockHilbertSchmidt A) (hF : ∀ j, IsFockHilbertSchmidt (F j)) :
    fockHSInner A (realHSCombination a F) = ∑ j, (a j : ℂ) * fockHSInner A (F j) := by
  rw [realHSCombination, hs_inner_finite_sum_right _ _ _ hA
    (fun j _ => hs_smul _ _ (hF j))]
  apply Finset.sum_congr rfl
  intro j _
  exact fock_hs_inner_smul_right _ _ _ hA (hF j)

lemma real_hs_combination_gram {J : Type*} [Fintype J] {ι κ : Type*}
    (a b : J → ℝ) (F : J → FockSpace ι →L[ℂ] FockSpace κ)
    (hF : ∀ j, IsFockHilbertSchmidt (F j)) :
    (fockHSInner (realHSCombination a F) (realHSCombination b F)).re =
      ∑ j, ∑ k, a j * (fockHSInner (F j) (F k)).re * b k := by
  have hb := real_hs_combination_hs b F hF
  rw [realHSCombination, hs_inner_finite_sum_left _ _ _
    (fun j _ => hs_smul _ _ (hF j)) hb, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hs_inner_scalar_left _ _ _ (hF j) hb,
    real_hs_combination_inner _ b F (hF j) hF, Finset.mul_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Complex.star_def, Complex.conj_ofReal, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    zero_mul, sub_zero, add_zero]
  ring

def affineQuadratureMean (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ)
    (b d : TwoModeQuadratureIndex → ℝ) (i : TwoModeQuadratureIndex) : ℝ :=
  (∑ j, S i j * d j) + b i

def transportedFockCovariance (S V : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ)
    (i j : TwoModeQuadratureIndex) : ℝ := ∑ a, ∑ b, S i a * V a b * S j b

lemma real_hs_centering_identity {J : Type*} [Fintype J] {ι κ : Type*}
    (a d : J → ℝ) (b : ℝ) (Q : FockSpace ι →L[ℂ] FockSpace κ)
    (R : J → FockSpace ι →L[ℂ] FockSpace κ) :
    realHSCombination a (fun j => R j - (d j : ℂ) • Q) +
      (((∑ j, a j * d j) + b : ℝ) : ℂ) • Q =
    realHSCombination a R + (b : ℂ) • Q := by
  simp only [realHSCombination, smul_sub, smul_smul, Finset.sum_sub_distrib,
    ← Finset.sum_smul, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [add_smul]
  abel

/-- The input is an actual graph identity on common quadrature domains.
The same output density obtains its finite energy and full covariance as conclusions. -/
theorem unitary_affine_finite_energy_covariance
    (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator)
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (S : TwoModeQuadratureIndex → TwoModeQuadratureIndex → ℝ)
    (b : TwoModeQuadratureIndex → ℝ)
    (hU : ∀ (x : FockSpace (ℕ × ℕ))
      (r : TwoModeQuadratureIndex → FockSpace (ℕ × ℕ)),
      (∀ i, HasQuadratureImage i x (r i)) → ∀ i,
        HasQuadratureImage i (U x) (U ((∑ j, (S i j : ℂ) • r j) + (b i : ℂ) • x))) :
    HasFiniteFockEnergy (fockUnitaryDensity U rho).operator ∧
      HasFockCovariance (fockUnitaryDensity U rho).operator
        (affineQuadratureMean S b (densityQuadratureMean rho he))
        (transportedFockCovariance S (finiteEnergyCovariance rho he)) := by
  let out := fockUnitaryDensity U rho
  let Q := CFC.sqrt rho.operator
  let R := quadratureOnSqrt rho.operator rho.positive he
  let F := centeredDensityQuadrature rho he
  let d := densityQuadratureMean rho he
  let raw := fun i => fockUnitaryChannel U
    (realHSCombination (S i) R + (b i : ℂ) • Q)
  let centered := fun i => fockUnitaryChannel U (realHSCombination (S i) F)
  have hQ := density_sqrt_hs rho
  have hR := quadrature_on_sqrt_hs rho.operator rho.positive he
  have hF := centered_density_quadrature_hs rho he
  have hsqrt : CFC.sqrt out.operator = fockUnitaryChannel U Q :=
    unitary_sqrt_transport U rho.operator rho.positive
  have hraw : ∀ i, IsFockHilbertSchmidt (raw i) := by
    intro i
    exact unitary_hs_transport U _
      (hs_add _ _ (real_hs_combination_hs (S i) R hR) (hs_smul _ _ hQ)).1
  have hcentered : ∀ i, IsFockHilbertSchmidt (centered i) := by
    intro i
    exact unitary_hs_transport U _ (real_hs_combination_hs (S i) F hF)
  have hdom : ∀ i k, HasQuadratureImage i (CFC.sqrt out.operator (ket k)) (raw i (ket k)) := by
    intro i k
    have h := hU (Q (U.symm (ket k))) (fun j => R j (U.symm (ket k)))
      (fun j => quadrature_on_sqrt_domain rho.operator rho.positive he j (U.symm (ket k))) i
    simpa only [hsqrt, raw, realHSCombination, fock_unitary_channel_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sum_apply] using h
  -- The positive spectral energy domain is established before the covariance identity.
  have hout : HasFiniteFockEnergy out.operator :=
    finite_energy_of_quadrature_sqrt_images out.operator out.positive raw hraw hdom
  refine ⟨hout, out.traceClass, out.positive, out.trace_one, centered, hcentered, ?_, ?_, ?_⟩
  · intro i k
    have hid : centered i + (affineQuadratureMean S b d i : ℂ) • CFC.sqrt out.operator = raw i := by
      rw [hsqrt]
      change fockUnitaryChannel U (realHSCombination (S i) F) +
        (affineQuadratureMean S b d i : ℂ) • fockUnitaryChannel U Q = _
      rw [← map_smul, ← map_add]
      apply congrArg (fockUnitaryChannel U)
      exact real_hs_centering_identity (S i) d (b i) Q R
    rw [hid]
    exact hdom i k
  · intro i
    rw [hsqrt]
    change fockHSInner (fockUnitaryChannel U Q)
      (fockUnitaryChannel U (realHSCombination (S i) F)) = 0
    rw [unitary_hs_gram_transport U Q _ hQ (real_hs_combination_hs (S i) F hF),
      real_hs_combination_inner Q (S i) F hQ hF]
    simp only [F, Q, centered_density_quadrature_mean, mul_zero, Finset.sum_const_zero]
  · intro i j
    symm
    change (fockHSInner (fockUnitaryChannel U (realHSCombination (S i) F))
      (fockUnitaryChannel U (realHSCombination (S j) F))).re = _
    rw [unitary_hs_gram_transport U _ _ (real_hs_combination_hs (S i) F hF)
      (real_hs_combination_hs (S j) F hF), real_hs_combination_gram (S i) (S j) F hF]
    rfl

end Inflation.Bosonic

import Inflation.Bosonic.PurificationEnergy

/-! The same density's intrinsic covariance is identified from any actual
Hilbert--Schmidt purification and its first-quadrature images. The reference
index of the purification is arbitrary. Only second moments are used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

lemma factor_row_pairing {κ : Type*} (rho : FockOperator (ℕ × ℕ))
    (T : FockSpace κ →L[ℂ] FockSpace (ℕ × ℕ))
    (hfactor : rho = T.comp T.adjoint) (x y : FockSpace (ℕ × ℕ)) :
    inner ℂ (T.adjoint x) (T.adjoint y) = inner ℂ x (rho y) := by
  rw [ContinuousLinearMap.adjoint_inner_left, hfactor]
  rfl

lemma density_sqrt_factorization (rho : FockDensity (ℕ × ℕ)) :
    rho.operator = (CFC.sqrt rho.operator).comp (CFC.sqrt rho.operator).adjoint := by
  rw [show (CFC.sqrt rho.operator).adjoint = CFC.sqrt rho.operator from
    (CFC.sqrt_nonneg rho.operator).isSelfAdjoint]
  exact (CFC.sqrt_mul_sqrt_self rho.operator rho.positive).symm

lemma purification_raw_gram {κ : Type*} (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator)
    (T : FockSpace κ →L[ℂ] FockSpace (ℕ × ℕ))
    (hfactor : rho.operator = T.comp T.adjoint)
    (R : (Fin 2 × Fin 2) → FockSpace κ →L[ℂ] FockSpace (ℕ × ℕ))
    (hR : ∀ i, IsFockHilbertSchmidt (R i))
    (hdom : ∀ i k, HasQuadratureImage i (T (ket k)) (R i (ket k)))
    (i j : Fin 2 × Fin 2) :
    fockHSInner (R i) (R j) =
      fockHSInner (quadratureOnSqrt rho.operator rho.positive he i)
        (quadratureOnSqrt rho.operator rho.positive he j) := by
  rw [fock_hs_inner_adjoint_flip _ _ (hR i) (hR j),
    fock_hs_inner_adjoint_flip _ _ (quadrature_on_sqrt_hs rho.operator rho.positive he i)
      (quadrature_on_sqrt_hs rho.operator rho.positive he j)]
  apply tsum_congr
  intro p
  rw [factor_quadrature_adjoint_row T (R j) j (hdom j),
    factor_quadrature_adjoint_row T (R i) i (hdom i),
    factor_quadrature_adjoint_row (CFC.sqrt rho.operator) _ j
      (fun k => quadrature_on_sqrt_domain rho.operator rho.positive he j (ket k)),
    factor_quadrature_adjoint_row (CFC.sqrt rho.operator) _ i
      (fun k => quadrature_on_sqrt_domain rho.operator rho.positive he i (ket k)),
    factor_row_pairing rho.operator T hfactor,
    factor_row_pairing rho.operator (CFC.sqrt rho.operator) (density_sqrt_factorization rho)]

lemma purification_first_moment {κ : Type*} (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator)
    (T : FockSpace κ →L[ℂ] FockSpace (ℕ × ℕ)) (hT : IsFockHilbertSchmidt T)
    (hfactor : rho.operator = T.comp T.adjoint)
    (R : (Fin 2 × Fin 2) → FockSpace κ →L[ℂ] FockSpace (ℕ × ℕ))
    (hR : ∀ i, IsFockHilbertSchmidt (R i))
    (hdom : ∀ i k, HasQuadratureImage i (T (ket k)) (R i (ket k)))
    (i : Fin 2 × Fin 2) :
    fockHSInner T (R i) = (densityQuadratureMean rho he i : ℂ) := by
  rw [← density_mean_as_complex]
  rw [fock_hs_inner_adjoint_flip _ _ hT (hR i),
    fock_hs_inner_adjoint_flip _ _ (density_sqrt_hs rho)
      (quadrature_on_sqrt_hs rho.operator rho.positive he i)]
  apply tsum_congr
  intro p
  rw [factor_quadrature_adjoint_row T (R i) i (hdom i),
    factor_quadrature_adjoint_row (CFC.sqrt rho.operator) _ i
      (fun k => quadrature_on_sqrt_domain rho.operator rho.positive he i (ket k)),
    factor_row_pairing rho.operator T hfactor,
    factor_row_pairing rho.operator (CFC.sqrt rho.operator) (density_sqrt_factorization rho)]

lemma real_centered_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (q x y : E) (a b : ℝ) (hqq : inner ℂ q q = 1)
    (hx : inner ℂ q x = (a : ℂ)) (hy : inner ℂ q y = (b : ℂ)) :
    (inner ℂ (x - (a : ℂ) • q) (y - (b : ℂ) • q)).re =
      (inner ℂ x y).re - a * b := by
  have hxq : inner ℂ x q = (a : ℂ) := by
    rw [← inner_conj_symm, hx, Complex.conj_ofReal]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, hx, hy, hxq, hqq, Complex.conj_ofReal,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  ring

/-- Intrinsic centered covariance expressed through the actual raw HS Gram. -/
theorem purification_intrinsic_covariance_raw (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (i j : Fin 2 × Fin 2) :
    finiteEnergyCovariance rho he i j =
      (fockHSInner (quadratureOnSqrt rho.operator rho.positive he i)
        (quadratureOnSqrt rho.operator rho.positive he j)).re -
      densityQuadratureMean rho he i * densityQuadratureMean rho he j := by
  let q := hsColumns (CFC.sqrt rho.operator) (density_sqrt_hs rho)
  let x := hsColumns (quadratureOnSqrt rho.operator rho.positive he i)
    (quadrature_on_sqrt_hs rho.operator rho.positive he i)
  let y := hsColumns (quadratureOnSqrt rho.operator rho.positive he j)
    (quadrature_on_sqrt_hs rho.operator rho.positive he j)
  have hi : hsColumns (centeredDensityQuadrature rho he i)
      (centered_density_quadrature_hs rho he i) =
        x - (densityQuadratureMean rho he i : ℂ) • q := by
    apply lp.ext
    funext k
    rfl
  have hj : hsColumns (centeredDensityQuadrature rho he j)
      (centered_density_quadrature_hs rho he j) =
        y - (densityQuadratureMean rho he j : ℂ) • q := by
    apply lp.ext
    funext k
    rfl
  change (inner ℂ (hsColumns _ (centered_density_quadrature_hs rho he i))
    (hsColumns _ (centered_density_quadrature_hs rho he j))).re = _
  rw [hi, hj]
  exact real_centered_inner q x y _ _ (density_sqrt_hs_inner rho)
    (density_mean_as_complex rho he i) (density_mean_as_complex rho he j)

def purificationMean {κ : Type*} (T : FockSpace κ →L[ℂ] FockSpace (ℕ × ℕ))
    (R : (Fin 2 × Fin 2) → FockSpace κ →L[ℂ] FockSpace (ℕ × ℕ)) (i : Fin 2 × Fin 2) : ℝ :=
  (fockHSInner T (R i)).re

def purificationCovariance {κ : Type*} (T : FockSpace κ →L[ℂ] FockSpace (ℕ × ℕ))
    (R : (Fin 2 × Fin 2) → FockSpace κ →L[ℂ] FockSpace (ℕ × ℕ))
    (i j : Fin 2 × Fin 2) : ℝ :=
  (fockHSInner (R i) (R j)).re - purificationMean T R i * purificationMean T R j

/-- The SAME density obtains both finite spectral energy and its original
HS-Gram covariance from actual purification and first-quadrature images. -/
theorem purification_finite_energy_covariance {κ : Type*}
    (rho : FockDensity (ℕ × ℕ))
    (T : FockSpace κ →L[ℂ] FockSpace (ℕ × ℕ)) (hT : IsFockHilbertSchmidt T)
    (hfactor : rho.operator = T.comp T.adjoint)
    (R : (Fin 2 × Fin 2) → FockSpace κ →L[ℂ] FockSpace (ℕ × ℕ))
    (hR : ∀ i, IsFockHilbertSchmidt (R i))
    (hdom : ∀ i k, HasQuadratureImage i (T (ket k)) (R i (ket k))) :
    HasFiniteFockEnergy rho.operator ∧
      HasFockCovariance rho.operator (purificationMean T R) (purificationCovariance T R) := by
  have he := purification_finite_energy rho.operator rho.positive T hfactor R hR hdom
  have hd : purificationMean T R = densityQuadratureMean rho he := by
    funext i
    simp only [purificationMean, purification_first_moment rho he T hT hfactor R hR hdom,
      Complex.ofReal_re]
  have hV : purificationCovariance T R = finiteEnergyCovariance rho he := by
    funext i j
    rw [purificationCovariance, hd, purification_raw_gram rho he T hfactor R hR hdom,
      purification_intrinsic_covariance_raw]
  refine ⟨he, ?_⟩
  rw [hd, hV]
  exact finite_energy_density_covariance rho he

end Inflation.Bosonic

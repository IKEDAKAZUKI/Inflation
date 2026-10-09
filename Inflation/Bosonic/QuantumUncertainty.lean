import Inflation.Bosonic.WeakCCR

/-! The actual centered Hilbert--Schmidt Gram equals the manuscript
uncertainty matrix for every finite-energy density. The canonical commutator
is derived from first-ladder graph forms, not a structure field. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder

lemma fock_hs_inner_sub_left {ι κ : Type*} (A B C : FockSpace ι →L[ℂ] FockSpace κ)
    (hA : IsFockHilbertSchmidt A) (hB : IsFockHilbertSchmidt B)
    (hC : IsFockHilbertSchmidt C) :
    fockHSInner (A-B) C=fockHSInner A C-fockHSInner B C := by
  simpa only [fockHSInner,ContinuousLinearMap.sub_apply,inner_sub_left] using
    (hs_inner_summable A C hA hC).tsum_sub (hs_inner_summable B C hB hC)

lemma fock_hs_inner_smul_left {ι κ : Type*} (z : ℂ) (A B : FockSpace ι →L[ℂ] FockSpace κ)
    (hA : IsFockHilbertSchmidt A) (hB : IsFockHilbertSchmidt B) :
    fockHSInner (z • A) B=star z*fockHSInner A B := by
  simpa only [fockHSInner,ContinuousLinearMap.smul_apply,inner_smul_left,Complex.star_def] using
    (hs_inner_summable A B hA hB).tsum_mul_left (star z)

/-- Sum the weak canonical forms with the actual square-root columns.
Normalization enters only through the proven density trace-one identity. -/
theorem uncentered_hs_ccr (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (i j : Fin 2 × Fin 2) :
    fockHSInner (quadratureOnSqrt rho.operator rho.positive he i)
      (quadratureOnSqrt rho.operator rho.positive he j)-
    fockHSInner (quadratureOnSqrt rho.operator rho.positive he j)
      (quadratureOnSqrt rho.operator rho.positive he i)=Complex.I*(Inflation.omega4 i j:ℂ) := by
  let Q := CFC.sqrt rho.operator
  let R := quadratureOnSqrt rho.operator rho.positive he
  have hQ := density_sqrt_hs rho
  have hR := quadrature_on_sqrt_hs rho.operator rho.positive he
  have hcoeff : ∀ k,inner ℂ (R i (ket k)) (R j (ket k))-
      inner ℂ (R j (ket k)) (R i (ket k))=
      Complex.I*(Inflation.omega4 i j:ℂ)*(‖Q (ket k)‖:ℂ)^2 := by
    intro k
    exact weak_fock_ccr
      (fun s=>annihilationOnSqrt rho.operator rho.positive he s (ket k))
      (fun s=>creationOnSqrt rho.operator rho.positive he s (ket k))
      (fun s=>annihilation_on_sqrt_domain rho.operator rho.positive he s (ket k))
      (fun s=>creation_on_sqrt_domain rho.operator rho.positive he s (ket k))
      (fun i=>R i (ket k))
      (fun i=>quadrature_on_sqrt_domain rho.operator rho.positive he i (ket k)) i j
  have hij : HasSum (fun k=>inner ℂ (R i (ket k)) (R j (ket k)))
      (fockHSInner (R i) (R j)) := (hs_inner_summable (R i) (R j) (hR i) (hR j)).hasSum
  have hji : HasSum (fun k=>inner ℂ (R j (ket k)) (R i (ket k)))
      (fockHSInner (R j) (R i)) := (hs_inner_summable (R j) (R i) (hR j) (hR i)).hasSum
  have hleft : HasSum (fun k=>inner ℂ (R i (ket k)) (R j (ket k))-
      inner ℂ (R j (ket k)) (R i (ket k)))
      (fockHSInner (R i) (R j)-fockHSInner (R j) (R i)) := hij.sub hji
  have hnorm : HasSum (fun k=>(‖Q (ket k)‖:ℂ)^2) 1 := by
    have h : HasSum (fun k=>inner ℂ (Q (ket k)) (Q (ket k))) (fockHSInner Q Q) :=
      (hs_inner_summable Q Q hQ hQ).hasSum
    rw [show fockHSInner Q Q=1 from density_sqrt_hs_inner rho] at h
    convert! h using 1
    funext k
    exact (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (Q (ket k))).symm
  have hleft' : HasSum (fun k=>Complex.I*(Inflation.omega4 i j:ℂ)*(‖Q (ket k)‖:ℂ)^2)
      (fockHSInner (R i) (R j)-fockHSInner (R j) (R i)) := by
    simpa only [hcoeff] using hleft
  have hright' : HasSum (fun k=>Complex.I*(Inflation.omega4 i j:ℂ)*(‖Q (ket k)‖:ℂ)^2)
      (Complex.I*(Inflation.omega4 i j:ℂ)) := by
    simpa only [mul_one] using hnorm.mul_left (Complex.I*(Inflation.omega4 i j:ℂ))
  exact hleft'.unique hright'

/-- Centering subtracts the real outer product of the actual means. -/
theorem centered_hs_moment_eq (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (i j : Fin 2 × Fin 2) :
    fockHSInner (centeredDensityQuadrature rho he i) (centeredDensityQuadrature rho he j)=
      fockHSInner (quadratureOnSqrt rho.operator rho.positive he i)
        (quadratureOnSqrt rho.operator rho.positive he j)-
        (densityQuadratureMean rho he i:ℂ)*(densityQuadratureMean rho he j:ℂ) := by
  have hQ := density_sqrt_hs rho
  have hR := quadrature_on_sqrt_hs rho.operator rho.positive he
  have hi : fockHSInner (quadratureOnSqrt rho.operator rho.positive he i)
      (CFC.sqrt rho.operator)=(densityQuadratureMean rho he i:ℂ) := by
    rw [fock_hs_inner_conj_symm _ _ hQ (hR i),density_mean_as_complex]
    exact Complex.conj_ofReal _
  unfold centeredDensityQuadrature
  rw [fock_hs_inner_sub_left _ _ _ (hR i) (hs_smul _ _ hQ)
    (hs_sub _ _ (hR j) (hs_smul _ _ hQ)),
    fock_hs_inner_sub_right _ _ _ (hR i) (hR j) (hs_smul _ _ hQ),
    fock_hs_inner_smul_left _ _ _ hQ (hs_sub _ _ (hR j) (hs_smul _ _ hQ)),
    fock_hs_inner_sub_right _ _ _ hQ (hR j) (hs_smul _ _ hQ),
    fock_hs_inner_smul_right _ _ _ (hR i) hQ,
    fock_hs_inner_smul_right _ _ _ hQ hQ,
    density_sqrt_hs_inner,density_mean_as_complex,hi]
  simp only [Complex.star_def,Complex.conj_ofReal]
  ring

/-- The antisymmetric imaginary part is unchanged by real centering. -/
theorem centered_hs_ccr (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (i j : Fin 2 × Fin 2) :
    fockHSInner (centeredDensityQuadrature rho he i) (centeredDensityQuadrature rho he j)-
      fockHSInner (centeredDensityQuadrature rho he j) (centeredDensityQuadrature rho he i)=
      Complex.I*(Inflation.omega4 i j:ℂ) := by
  rw [centered_hs_moment_eq,centered_hs_moment_eq]
  linear_combination uncentered_hs_ccr rho he i j

/-- Exactly the manuscript convention: V+i(Omega direct-sum Omega)/2. -/
def fockUncertaintyMatrix (V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun i j=>(V i j:ℂ)+Complex.I*(Inflation.omega4 i j:ℂ)/2

/-- Full equality, including all off-diagonal imaginary entries. -/
theorem finite_energy_gram_uncertainty_identity (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) :
    (fun i j=>fockHSInner (centeredDensityQuadrature rho he i)
      (centeredDensityQuadrature rho he j))=fockUncertaintyMatrix (finiteEnergyCovariance rho he) := by
  funext i j
  have hskew := congrArg Complex.im (centered_hs_ccr rho he i j)
  have hconj := fock_hs_inner_conj_symm _ _
    (centered_density_quadrature_hs rho he i) (centered_density_quadrature_hs rho he j)
  rw [hconj] at hskew
  simp only [Complex.sub_im,Complex.star_def,Complex.conj_im,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,one_mul,zero_add] at hskew
  apply Complex.ext
  · simp [fockUncertaintyMatrix,finiteEnergyCovariance]
  · simp only [fockUncertaintyMatrix,Complex.add_im,Complex.ofReal_im,
      Complex.div_ofNat_im,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,zero_mul,one_mul,zero_add]
    linarith

/-- Actual quantum uncertainty for every finite-energy two-mode density. -/
theorem finite_energy_quantum_uncertainty (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) :
    Matrix.PosSemidef (fockUncertaintyMatrix (finiteEnergyCovariance rho he)) := by
  rw [← finite_energy_gram_uncertainty_identity rho he]
  exact finite_energy_complex_moment_posSemidef rho he

/-- Any witness of the unchanged covariance predicate has the same uncertainty
matrix as the constructed one; neither Gaussianity nor purity is assumed. -/
theorem mixed_fock_quantum_uncertainty (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator)
    {d : (Fin 2 × Fin 2) → ℝ} {V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ}
    (h : HasFockCovariance rho.operator d V) : Matrix.PosSemidef (fockUncertaintyMatrix V) := by
  have hsame := mixed_fock_moments_unique h (finite_energy_density_covariance rho he)
  rw [hsame.2]
  exact finite_energy_quantum_uncertainty rho he

end Inflation.Bosonic

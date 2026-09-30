import Mukanov.Bosonic.AffineCovarianceTransport
import Mukanov.Bosonic.SameSourceOutputMoments

/-! Independent source-facing specifications for review v34 / external v25.
These specifications use the original spectral energy and HS-Gram covariance.
The actual purification and graph identities are explicit inputs. Constructing
those inputs from a general Gaussian Weyl law or the MS/QSI model is still open. -/
noncomputable section
set_option autoImplicit false
namespace Mukanov.PaperSpecV34
open Mukanov.Bosonic InnerProductSpace
open scoped ComplexOrder BigOperators

/-- Arbitrary mixed densities and the original two-mode spectral weight. -/
def OriginalEnergyCovarianceDomain : Prop :=
  ∀ rho : FockDensity (ℕ × ℕ),
    Summable (fun p : ℕ × ℕ =>
      ((p.1 : ℝ) + (p.2 : ℝ) + 1) * (inner ℂ (ket p) (rho.operator (ket p))).re) ↔
    ∃ (d : (Fin 2 × Fin 2) → ℝ) (V : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℝ),
      HasFockCovariance rho.operator d V

theorem originalEnergyCovarianceDomain_checked : OriginalEnergyCovarianceDomain := by
  intro rho
  exact finite_energy_iff_covariance rho

/-- A rectangular factor of the actual density gives its intrinsic moments.
Neither output energy nor a desired covariance formula is a premise. -/
def OriginalPurificationMoments : Prop :=
  ∀ (κ : Type) (rho : FockDensity (ℕ × ℕ))
    (T : FockSpace κ →L[ℂ] FockSpace (ℕ × ℕ)),
    IsFockHilbertSchmidt T → rho.operator = T.comp T.adjoint →
    ∀ (R : (Fin 2 × Fin 2) → FockSpace κ →L[ℂ] FockSpace (ℕ × ℕ)),
      (∀ i, IsFockHilbertSchmidt (R i)) →
      (∀ i k, HasQuadratureImage i (T (ket k)) (R i (ket k))) →
      HasFiniteFockEnergy rho.operator ∧
      HasFockCovariance rho.operator
        (fun i => (fockHSInner T (R i)).re)
        (fun i j => (fockHSInner (R i) (R j)).re -
          (fockHSInner T (R i)).re * (fockHSInner T (R j)).re)

theorem originalPurificationMoments_checked : OriginalPurificationMoments := by
  intro κ rho T hT hf R hR hd
  exact purification_finite_energy_covariance rho T hT hf R hR hd

/-- The actual affine graph implementation yields the same transformed
mixed density's energy, mean, and covariance, with no Gaussian restriction. -/
def OriginalAffineUnitaryMoments : Prop :=
  ∀ (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator)
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (S : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℝ) (b : (Fin 2 × Fin 2) → ℝ),
    (∀ (x : FockSpace (ℕ × ℕ)) (r : (Fin 2 × Fin 2) → FockSpace (ℕ × ℕ)),
      (∀ i, HasQuadratureImage i x (r i)) → ∀ i,
      HasQuadratureImage i (U x) (U ((∑ j, (S i j : ℂ) • r j) + (b i : ℂ) • x))) →
    HasFiniteFockEnergy (fockUnitaryDensity U rho).operator ∧
      HasFockCovariance (fockUnitaryDensity U rho).operator
        (fun i => (∑ j, S i j * densityQuadratureMean rho he j) + b i)
        (fun i j => ∑ a, ∑ c, S i a * finiteEnergyCovariance rho he a c * S j c)

theorem originalAffineUnitaryMoments_checked : OriginalAffineUnitaryMoments := by
  intro rho he U S b hU
  exact unitary_affine_finite_energy_covariance rho he U S b hU

/-- The output is literally the same channel's original source-TMSV output.
A model-specific construction of T and its graph images must still be supplied. -/
def OriginalSameSourceOutputMoments : Prop :=
  ∀ (κ : Type) (C : FockChannel ℕ ℕ) (n : ℝ) (hn : 0 < n)
    (T : FockSpace κ →L[ℂ] FockSpace (ℕ × ℕ)),
    IsFockHilbertSchmidt T →
    (C.sourceTMSVOutput n hn).val = T.comp T.adjoint →
    ∀ (R : (Fin 2 × Fin 2) → FockSpace κ →L[ℂ] FockSpace (ℕ × ℕ)),
      (∀ i, IsFockHilbertSchmidt (R i)) →
      (∀ i k, HasQuadratureImage i (T (ket k)) (R i (ket k))) →
      HasFiniteFockEnergy (C.sourceTMSVOutput n hn).val ∧
      HasFockCovariance (C.sourceTMSVOutput n hn).val
        (fun i => (fockHSInner T (R i)).re)
        (fun i j => (fockHSInner (R i) (R j)).re -
          (fockHSInner T (R i)).re * (fockHSInner T (R j)).re)

theorem originalSameSourceOutputMoments_checked : OriginalSameSourceOutputMoments := by
  intro κ C n hn T hT hf R hR hd
  exact C.source_tmsv_purification_moments n hn T hT hf R hR hd

end Mukanov.PaperSpecV34

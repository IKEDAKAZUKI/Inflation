import Inflation.Bosonic.PurificationCovariance
import Inflation.Bosonic.LocalChannelTMSV

/-! Moment identification for the literal source-TMSV output of an existing
channel. An actual purification factor and its Hilbert--Schmidt first-quadrature
images are inputs. Output finite energy and intrinsic covariance are conclusions.
Construction of these factors from a general Gaussian Weyl law remains separate. -/
noncomputable section
set_option autoImplicit false
namespace Inflation.Bosonic
open InnerProductSpace
open scoped ComplexOrder

/-- All output occurrences are the same `C.sourceTMSVOutput n hn`. -/
theorem FockChannel.source_tmsv_purification_moments {κ : Type*}
    (C : FockChannel ℕ ℕ) (n : ℝ) (hn : 0 < n)
    (T : FockSpace κ →L[ℂ] FockSpace (ℕ × ℕ)) (hT : IsFockHilbertSchmidt T)
    (hfactor : (C.sourceTMSVOutput n hn).val = T.comp T.adjoint)
    (R : (Fin 2 × Fin 2) → FockSpace κ →L[ℂ] FockSpace (ℕ × ℕ))
    (hR : ∀ i, IsFockHilbertSchmidt (R i))
    (hdom : ∀ i k, HasQuadratureImage i (T (ket k)) (R i (ket k))) :
    HasFiniteFockEnergy (C.sourceTMSVOutput n hn).val ∧
      HasFockCovariance (C.sourceTMSVOutput n hn).val
        (purificationMean T R) (purificationCovariance T R) := by
  have hd := (C.source_tmsv_output_pt_domain n hn).1
  let rho : FockDensity (ℕ × ℕ) :=
    ⟨(C.sourceTMSVOutput n hn).val, (C.sourceTMSVOutput n hn).property, hd.1, hd.2⟩
  exact purification_finite_energy_covariance rho T hT hfactor R hR hdom

end Inflation.Bosonic

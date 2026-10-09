import Mukanov.Persistent.UVConstruction
import Mukanov.Gaussian.ConstructedCovariance

namespace Mukanov
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- The UV kernel conditions construct the normalized solution, its unique
initial-value evolution, and a physical pure covariance on the same half-line.
No F, propagator, covariance, or desired error conclusion is supplied as data. -/
theorem uv_constructed_evolution_and_covariance {d : UVKernelData} {xMin cK a : ℝ}
    (h : UVHypotheses d xMin cK) (ha : xMin ≤ a)
    (hsmall : ∀ x ∈ Ici a, ‖d.P x‖ ≤ (1 / 2 : ℝ))
    (hr : AEStronglyMeasurable d.KremRot (volume.restrict (Ici a)))
    (hm : AEStronglyMeasurable
      (fun x => nearIdentityGenerator (d.P x) (d.KoscRot x) (d.KremRot x))
      (volume.restrict (Ici a)))
    (hco : ContinuousOn d.KoscRot (Ioi xMin))
    (hcL : ContinuousOn
      (fun x => nearIdentityGenerator (d.P x) (d.KoscRot x) (d.KremRot x)) (Ioi a))
    (hK : ∀ x ∈ Ioi a, (d.KoscRot x + d.KremRot x).transpose * omega4 +
      omega4 * (d.KoscRot x + d.KremRot x) = 0) :
    ∃ F : ℝ → Mat4, Tendsto F atTop (𝓝 (1 : Mat4)) ∧
      (∀ x ∈ Ioi a, HasDerivAt F ((d.KoscRot x + d.KremRot x) * F x) x) ∧
      (∀ x ∈ Ioi a, IsPaperSymplectic (F x)) ∧
      (∀ y ∈ Ioi a, fundamentalFlow F y y = 1 ∧
        (∀ x ∈ Ioi a, HasDerivAt (fun z => fundamentalFlow F z y)
          ((d.KoscRot x + d.KremRot x) * fundamentalFlow F x y) x) ∧
        (∀ G : ℝ → Mat4,
          (∀ x ∈ Ioi a, HasDerivAt G ((d.KoscRot x + d.KremRot x) * G x) x) →
          G y = 1 → ∀ x ∈ Ioi a, G x = fundamentalFlow F x y)) ∧
      (∀ x ∈ Ioi a, (symplecticVacuumCovariance (F x)).PosSemidef ∧
        (covariance4Uncertainty (symplecticVacuumCovariance (F x))).PosSemidef ∧
        symplecticVacuumCovariance (F x) * omega4 * symplecticVacuumCovariance (F x) =
          (1 / 4 : ℝ) • omega4) ∧
      (∀ x ∈ Ioi a, ∀ y ∈ Ioi a,
        fundamentalFlow F x y * symplecticVacuumCovariance (F y) *
          (fundamentalFlow F x y).transpose = symplecticVacuumCovariance (F x)) := by
  obtain ⟨F, ht, hd, hs, _hi⟩ :=
    uv_constructed_normalized_fundamental h ha hsmall hr hm hco hcL hK
  refine ⟨F, ht, hd, hs, ?_, ?_, ?_⟩
  · intro y hy
    exact normalized_fundamental_initial_value hd hK ht hy
  · intro x hx
    exact ⟨symplecticVacuumCovariance_psd (F x), symplecticVacuum_uncertainty (hs x hx),
      symplecticVacuum_purity (hs x hx)⟩
  · intro x _hx y hy
    exact fundamentalFlow_covariance_consistency F x y (hs y hy)

end Mukanov

import Mukanov.Persistent.ConstantTurnSeparation

namespace Mukanov.PaperSpecV12
open Filter Topology Set
open scoped Matrix.Norms.L2Operator

/-- An actual response on the explicit preparation sequence, not an abstract orbit. -/
def ActualResponseLimit : Prop :=
  ∀ (d : UVKernelData) (F W : ℝ → Mat4) (a r x phi : ℝ),
    (∀ u, d.r u = r) → r ≠ 0 → 0 < x → 0 < d.xStar →
    (∀ u > a, IsPaperSymplectic (F u)) → Tendsto F atTop (𝓝 1) →
    (∀ u > a, W u = restoredFundamental d.rawFrame F u) →
    Tendsto (fun j => flowResponse W x (preparationSubsequence x r phi j)) atTop
      (𝓝 (Matrix.det (systemBlock (W x * bsRotation4 (-d.theta x-phi)))))

theorem actualResponseLimit_checked : ActualResponseLimit := by
  intro d F W a r x phi hr hne hx hs hF ht htail
  exact constant_turn_response_subsequence hr hne hx hs hF ht htail phi

/-- Nonconvergence requires the determinant gap, not just asymptotic periodicity. -/
def ActualResponseNonlimit : Prop :=
  ∀ (d : UVKernelData) (F W : ℝ → Mat4) (a r x : ℝ),
    (∀ u, d.r u = r) → r ≠ 0 → 0 < x → 0 < d.xStar →
    (∀ u > a, IsPaperSymplectic (F u)) → Tendsto F atTop (𝓝 1) →
    (∀ u > a, W u = restoredFundamental d.rawFrame F u) →
    a < x → ‖F x-1‖ < (1/2 : ℝ) →
    ¬ ∃ L, Tendsto (flowResponse W x) atTop (𝓝 L)

theorem actualResponseNonlimit_checked : ActualResponseNonlimit := by
  intro d F W a r x hr hne hx hs hF ht htail hxa hsmall
  exact constant_turn_response_nonlimit hr hne hx hs hF ht htail hxa hsmall

end Mukanov.PaperSpecV12

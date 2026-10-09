import Mukanov.Analysis.VolterraConstruction

namespace Mukanov
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator

/-- Uniqueness on the physical half-line does not require any equation below
its endpoint. Values of the competing solutions below a are irrelevant. -/
theorem volterra_halfLine_unique {a : ℝ} {L : ℝ → Mat4}
    (hL : IntegrableOn L (Ioi a)) (Z W : MatrixBCF)
    (hZ : ∀ x ≥ a, Z x = 1 - ∫ u in Ioi x, L u * Z u)
    (hW : ∀ x ≥ a, W x = 1 - ∫ u in Ioi x, L u * W u) :
    ∀ x ≥ a, Z x = W x := by
  let K := volterraCutoff a L
  have hKi : Integrable K := volterraCutoff_integrable hL
  have he (V : MatrixBCF) (x : ℝ) (hx : a ≤ x) :
      volterraCLM K hKi V x = ∫ u in Ioi x, L u * V u := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    simp [K, volterraCutoff, show u ∈ Ioi a from hx.trans_lt hu]
  let D := Z - W
  have hd (x : ℝ) (hx : a ≤ x) : D x = -volterraCLM K hKi D x := by
    change Z x - W x = -(volterraCLM K hKi (Z - W) x)
    rw [map_sub]
    change Z x - W x = -(volterraCLM K hKi Z x - volterraCLM K hKi W x)
    rw [he Z x hx, he W x hx, hZ x hx, hW x hx]
    abel
  have hi : ∀ n x, a ≤ x → volterraIter K hKi n D x = D x := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih =>
      intro x hx
      change -(∫ u in Ioi x, K u * volterraIter K hKi n D u) = D x
      calc
        _ = -(∫ u in Ioi x, K u * D u) := by
          congr 1
          apply setIntegral_congr_fun measurableSet_Ioi
          intro u hu
          change K u * volterraIter K hKi n D u = K u * D u
          rw [ih u (hx.trans hu.le)]
        _ = D x := (hd x hx).symm
  intro x hx
  have ht := ((Real.summable_pow_div_factorial (volterraTail K x)).mul_right ‖D‖).tendsto_atTop_zero
  have hb : ∀ n, ‖D x‖ ≤ volterraTail K x ^ n / (n.factorial : ℝ) * ‖D‖ := by
    intro n
    simpa only [hi n x hx] using volterraIter_pointwise K hKi D n x
  have hn : ‖D x‖ ≤ 0 := ge_of_tendsto ht (Eventually.of_forall hb)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg (D x))))

end Mukanov

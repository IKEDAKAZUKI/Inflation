import Inflation.Modulation.OrderedLimit
import Inflation.Modulation.AdjointUVLimit
import Inflation.Modulation.PhysicalPairing

/-! Construction of every analytic connection datum for the same normalized
physical flow. Positive ultraviolet mass and the conserved pairing prove
nonzero normalization and a nonzero late functional simultaneously. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Filter Topology Features
open scoped Matrix.Norms.L2Operator

theorem actualAdjoint_nonzero_somewhere (r m : ℝ) (hr : r ≠ 0) :
    ∃ x : ℝ,0<x ∧ actualAdjoint r m x ≠ 0 := by
  let c := legendreEndpointCoefficient r (physicalMassSq r m)
  have hc : c ≠ 0 := legendreEndpointCoefficient_ne_zero r _ hr
  have hp := norm_pos_iff.mpr (connection_coefficients_nonzero c r hc hr).2
  have hD : 0<8*(‖connectionPlus c r‖^2+‖connectionMinus c r‖^2) := by positivity
  have hm := (actualAdjoint_gram_limits r m hr).1
  obtain ⟨x,hx,hpos⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hm.eventually (Ioi_mem_nhds hD))).exists
  refine ⟨x,hx,?_⟩
  intro hz
  rw [hz,rowMass_coordinates] at hpos
  simp at hpos

theorem physicalPairingRow_ne_zero (r m : ℝ) (hr : r ≠ 0)
    (W : ℝ → Mat4) (hW : NormalizedPhysicalFlow r m W) :
    physicalPairingRow r m W ≠ 0 := by
  obtain ⟨x,hx,hw⟩ := actualAdjoint_nonzero_somewhere r m hr
  intro hK
  apply hw
  rw [physicalPairingRow_reconstruction r m hr W hW x hx,hK,dualRow_zero]

theorem actualNormalization_ne_zero (r m : ℝ) (hr : r ≠ 0) :
    actualNormalization r m ≠ 0 := by
  obtain ⟨W,hW⟩ := normalized_physical_flow_exists r m hr
  obtain ⟨L,hL⟩ := physical_scaled_matrix_limit_exists r m hr W hW
  have hK := physicalPairingRow_ne_zero r m hr W hW
  have he := physicalPairingRow_eq_scaled_late r m hr W hW L hL
  intro hN
  apply hK
  rw [he,hN,zero_smul]

 /-- The full evidence is constructed from the original model and its
 normalized physical fundamental matrix, with no connection data as input. -/
theorem connection_data_exists (r m : ℝ) (hr : r ≠ 0)
    (W : ℝ → Mat4) (hW : NormalizedPhysicalFlow r m W) :
    Nonempty (ConnectionData r W) := by
  obtain ⟨L,hL⟩ := physical_scaled_matrix_limit_exists r m hr W hW
  have hK := physicalPairingRow_ne_zero r m hr W hW
  have he := physicalPairingRow_eq_scaled_late r m hr W hW L hL
  have hN : actualNormalization r m ≠ 0 := by
    intro hN
    apply hK
    rw [he,hN,zero_smul]
  have hL0 : L ≠ 0 := by
    intro hL0
    apply hK
    rw [he,hL0,smul_zero]
  have hid := actualAdjoint_late_identification r m hr W hW L hL
  obtain ⟨hm,hd⟩ := actualAdjoint_gram_limits r m hr
  refine ⟨{
    lateVector := L
    endpointCoefficient := legendreEndpointCoefficient r (physicalMassSq r m)
    normalization := actualNormalization r m
    lateVector_ne_zero := hL0
    endpoint_ne_zero := legendreEndpointCoefficient_ne_zero r _ hr
    normalization_ne_zero := hN
    late_row := scaled_matrix_curvature_limit W L hL
    mass_asymptotic := ?_
    determinant_asymptotic := ?_
  }⟩
  · apply hm.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact congrArg rowMass (hid x hx)
  · apply hd.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact congrArg rowDet (hid x hx)

 /-- The ordered physical limits for every normalized physical flow. -/
theorem physical_ordered_modulation_limit (r m : ℝ) (hr : r ≠ 0)
    (W : ℝ → Mat4) (hW : NormalizedPhysicalFlow r m W) :
    (∀ ell>0,Tendsto (relativeResponse W ell) atTop (𝓝 (rowInvariant (observeRow (W ell))))) ∧
    Tendsto (fun ell => rowInvariant (observeRow (W ell))) (𝓝[>] (0 : ℝ))
      (𝓝 (sech (Real.pi*|r|/2))) := by
  obtain ⟨evidence⟩ := connection_data_exists r m hr W hW
  exact ordered_modulation_limit_of_connection r m hr W hW evidence

 /-- The constant-turn modulation law for nonzero coupling and nonnegative mass,
 with the preparation limit taken before the late-time limit. -/
theorem physical_modulation_theorem : AsymptoticModulationLaw := by
  intro r m hr _hm
  obtain ⟨W,hW⟩ := normalized_physical_flow_exists r m hr
  obtain ⟨hinner,houter⟩ := physical_ordered_modulation_limit r m hr W hW
  exact ⟨W,hW,hinner,houter⟩

end Inflation.Modulation

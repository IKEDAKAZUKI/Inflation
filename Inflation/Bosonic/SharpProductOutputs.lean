import Inflation.Bosonic.SharpPreparedMaps
import Inflation.Bosonic.ReferencePositionAnalysis

/-! Original product inputs and the actual sharp-reference output integral. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace Filter Topology FockTraceClass
open scoped ENNReal ComplexOrder

def positionDyadWeight (x y : FockSpace ℕ) (q : ℝ) : ℂ :=
  positionAnalysis x q * star (positionAnalysis y q)

lemma position_dyad_weight_integrable (x y : FockSpace ℕ) : Integrable (positionDyadWeight x y) := by
  change Integrable (fun q : ℝ => positionAnalysis x q * star (positionAnalysis y q))
  have h := MeasureTheory.L2.integrable_inner (𝕜:=ℂ) (positionAnalysis y) (positionAnalysis x)
  simpa only [positionDyadWeight,RCLike.inner_apply,starRingEnd_apply] using h

lemma sharp_product_integrable (out : ℝ → FockSpace ℕ) (hout : Continuous out)
    (hn : ∀ q, ‖out q‖=1) (x y : FockSpace ℕ) :
    Integrable (fun q : ℝ => positionDyadWeight x y q • rankOneOp (out q) (out q)) := by
  have hi := position_dyad_weight_integrable x y
  have hc := trace_dyad_continuous.comp (hout.prodMk hout)
  apply hi.norm.mono' (hi.aestronglyMeasurable.smul hc.aestronglyMeasurable)
  filter_upwards [] with q
  change ‖positionDyadWeight x y q • rankOneOp (out q) (out q)‖ ≤ ‖positionDyadWeight x y q‖
  simp only [norm_smul,rankOneOp_norm,hn,mul_one,le_refl]

def sharpProductIntegral (out : ℝ → FockSpace ℕ) (x y : FockSpace ℕ) : FockTraceClass ℕ :=
  ∫ q : ℝ, positionDyadWeight x y q • rankOneOp (out q) (out q)

def sharpReferenceMap (out : ℝ → FockSpace ℕ) (hout : Continuous out) (hn : ∀ q, ‖out q‖=1)
    (κ : Type*) : FockTraceClass (ℕ × κ) →L[ℂ] FockTraceClass (ℕ × κ) :=
  preparedSpectralMap (positionReferenceIsometry (κ:=κ)) out hout hn

/-- Product compatibility is derived using the same reference vector on both sides. -/
theorem sharp_reference_product_dyad (out : ℝ → FockSpace ℕ) (hout : Continuous out)
    (hn : ∀ q, ‖out q‖=1) {κ : Type*} (r : FockSpace κ) (x y : FockSpace ℕ) :
    sharpReferenceMap out hout hn κ (rightProduct r (rankOneOp x y)) =
      rightProduct r (sharpProductIntegral out x y) := by
  rw [right_product_rankOne,sharpReferenceMap,prepared_spectral_dyad_integral,
    sharpProductIntegral,← (rightProduct r).integral_comp_comm (sharp_product_integrable out hout hn x y)]
  apply integral_congr_ae
  filter_upwards [position_reference_product_ae x r,position_reference_product_ae y r] with q hx hy
  change rankOneOp (fockProduct (out q) (positionReferenceAnalysis (fockProduct x r) q))
      (fockProduct (out q) (positionReferenceAnalysis (fockProduct y r) q)) = _
  rw [hx,hy,fock_product_smul_right,fock_product_smul_right,
    rankOneOp_smul_left,rankOneOp_smul_right,smul_smul,map_smul,right_product_rankOne]
  rfl

end Inflation.Bosonic

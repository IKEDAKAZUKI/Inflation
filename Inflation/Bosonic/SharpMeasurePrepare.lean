import Inflation.Bosonic.SharpProductOutputs
import Inflation.Bosonic.PureLossLocal

/-! An actual sharp measurement and pure-state preparation channel.
Every reference extension is constructed from the same original position
transform, and its product compatibility is proved on all complex inputs. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace Filter Topology FockTraceClass
open scoped ENNReal ComplexOrder

lemma unit_reference_drop_product (x : FockSpace ℕ) :
    unitReferenceDrop ℕ (fockProduct x (ket ()))=x := by
  apply lp.ext
  funext i
  change fockProduct x (ket ()) (i,())=x i
  simp [fock_product_apply]

theorem unit_reference_drop_trace_product (T : FockTraceClass ℕ) :
    isometryPush (unitReferenceDrop ℕ) (rightProduct (ket ()) T)=T := by
  have he : (isometryPush (unitReferenceDrop ℕ)).comp (rightProduct (ket ())) =
      ContinuousLinearMap.id ℂ (FockTraceClass ℕ) := by
    apply trace_map_ext_matrix_units
    intro i j
    simp only [ContinuousLinearMap.comp_apply,right_product_rankOne,isometryPush_rankOne,
      unit_reference_drop_product,ContinuousLinearMap.id_apply]
  exact congrArg (fun L : FockTraceClass ℕ →L[ℂ] FockTraceClass ℕ => L T) he

def sharpLocalMap (out : ℝ → FockSpace ℕ) (hout : Continuous out) (hn : ∀ q, ‖out q‖=1) :
    FockTraceClass ℕ →L[ℂ] FockTraceClass ℕ :=
  (isometryPush (unitReferenceDrop ℕ)).comp
    ((sharpReferenceMap out hout hn Unit).comp (rightProduct (ket ())))

lemma sharp_local_dyad (out : ℝ → FockSpace ℕ) (hout : Continuous out) (hn : ∀ q, ‖out q‖=1)
    (x y : FockSpace ℕ) : sharpLocalMap out hout hn (rankOneOp x y)=sharpProductIntegral out x y := by
  simp only [sharpLocalMap,ContinuousLinearMap.comp_apply,sharp_reference_product_dyad,
    unit_reference_drop_trace_product]

theorem sharp_reference_product (out : ℝ → FockSpace ℕ) (hout : Continuous out)
    (hn : ∀ q, ‖out q‖=1) {κ : Type*} (y : FockSpace κ) (T : FockTraceClass ℕ) :
    sharpReferenceMap out hout hn κ (rightProduct y T)=rightProduct y (sharpLocalMap out hout hn T) := by
  have he : (sharpReferenceMap out hout hn κ).comp (rightProduct y)=
      (rightProduct y).comp (sharpLocalMap out hout hn) := by
    apply trace_map_ext_matrix_units
    intro i j
    simp only [ContinuousLinearMap.comp_apply,sharp_reference_product_dyad,sharp_local_dyad]
  exact congrArg (fun L : FockTraceClass ℕ →L[ℂ] FockTraceClass (ℕ × κ) => L T) he

lemma sharp_local_positive (out : ℝ → FockSpace ℕ) (hout : Continuous out)
    (hn : ∀ q, ‖out q‖=1) (T : FockTraceClass ℕ) (hT : 0 ≤ T.val) :
    0 ≤ (sharpLocalMap out hout hn T).val := by
  exact sandwich_nonneg (unitReferenceDrop ℕ).toContinuousLinearMap _
    (prepared_spectral_positive (positionReferenceIsometry (κ:=Unit)) out hout hn _
      (sandwich_nonneg (fockRightEmbed (ket ())) T hT))

lemma sharp_local_trace (out : ℝ → FockSpace ℕ) (hout : Continuous out)
    (hn : ∀ q, ‖out q‖=1) (T : FockTraceClass ℕ) : trace (sharpLocalMap out hout hn T)=trace T := by
  simp only [sharpLocalMap,ContinuousLinearMap.comp_apply,isometryPush_trace,sharpReferenceMap,
    prepared_spectral_trace]
  exact right_product_trace (ket ()) (ket_norm ()) T

/-- The original sharp output maps form a complete trace-preserving channel. -/
def sharpMeasurePrepare (out : ℝ → FockSpace ℕ) (hout : Continuous out)
    (hn : ∀ q, ‖out q‖=1) : FockChannel ℕ ℕ where
  map := sharpLocalMap out hout hn
  positive := sharp_local_positive out hout hn
  trace_preserving := sharp_local_trace out hout hn
  tensor := sharpReferenceMap out hout hn
  tensor_positive := fun κ => prepared_spectral_positive (positionReferenceIsometry (κ:=κ)) out hout hn
  tensor_trace := fun κ => prepared_spectral_trace (positionReferenceIsometry (κ:=κ)) out hout hn
  tensor_product := fun _κ => sharp_reference_product out hout hn

/-- Closed separability is derived for every reference and every actual density. -/
theorem sharp_measure_prepare_eb (out : ℝ → FockSpace ℕ) (hout : Continuous out)
    (hn : ∀ q, ‖out q‖=1) : (sharpMeasurePrepare out hout hn).IsEntanglementBreaking := by
  intro κ T hT
  exact prepared_spectral_separable (positionReferenceIsometry (κ:=κ)) out hout hn T hT

/-- Trace-norm integrability of the same channel's actual outcome density. -/
theorem sharp_reference_output_integral (out : ℝ → FockSpace ℕ) (hout : Continuous out)
    (hn : ∀ q, ‖out q‖=1) (κ : Type) (T : FockTraceClass (ℕ × κ)) :
    let J := preparedSpectralIsometry (positionReferenceIsometry (κ:=κ)) out hout hn
    Integrable (fun q : ℝ => spectralReduction J T q) ∧
      (sharpMeasurePrepare out hout hn).tensor κ T=∫ q : ℝ, spectralReduction J T q :=
  prepared_spectral_all_input_integral (positionReferenceIsometry (κ:=κ)) out hout hn T

end Inflation.Bosonic

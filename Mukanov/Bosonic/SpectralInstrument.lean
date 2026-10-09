import Mukanov.Bosonic.SharpMeasurePrepare

/-! Selective instruments for the same L1 spectral output construction.
Their countable additivity is in trace norm on every complex input. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open MeasureTheory InnerProductSpace Filter Topology FockTraceClass
open scoped ENNReal ComplexOrder

section Instrument
variable {ι κ : Type*} (J : FockSpace ι →ₗᵢ[ℂ] RealL2 (FockSpace κ))

def spectralInstrument (B : Set ℝ) : FockTraceClass ι →L[ℂ] FockTraceClass κ :=
  (realSetIntegral B).comp (spectralReduction J)

@[simp] theorem spectral_instrument_univ :
    spectralInstrument J Set.univ=spectralTraceMap J := rfl

theorem spectral_instrument_norm (B : Set ℝ) (T : FockTraceClass ι) :
    ‖spectralInstrument J B T‖ ≤ ‖T‖ := by
  let f := spectralReduction J T
  change ‖∫ q in B, f q‖ ≤ ‖T‖
  have h : (∫ q in B, ‖f q‖) ≤ ∫ q : ℝ, ‖f q‖ :=
    setIntegral_le_integral (L1.integrable_coeFn f).norm
      (Eventually.of_forall (fun q => norm_nonneg (f q)))
  calc
    _ ≤ ∫ q in B, ‖f q‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ q : ℝ, ‖f q‖ := h
    _ = ‖f‖ := (L1.norm_eq_integral_norm f).symm
    _ ≤ ‖T‖ := spectral_reduction_norm J T

theorem spectral_instrument_positive (B : Set ℝ) (T : FockTraceClass ι) (hT : 0 ≤ T.val) :
    0 ≤ (spectralInstrument J B T).val := by
  apply positive_map_of_rank_one (spectralInstrument J B) _ T hT
  intro x
  change 0 ≤ toOperator (realSetIntegral B (spectralReduction J (rankOneOp x x)))
  rw [spectral_reduction_dyad,real_set_integral_apply,
    ← toOperator.integral_comp_comm (L1.integrable_coeFn (realL2Dyad (J x) (J x))).integrableOn]
  have he : (fun q => toOperator (realL2Dyad (J x) (J x) q)) =ᵐ[volume.restrict B]
      fun q => (rankOneOp (J x q) (J x q)).val := by
    filter_upwards [(real_L2_dyad_ae (J x) (J x)).filter_mono ae_restrict_le] with q hq
    rw [hq]
    rfl
  rw [integral_congr_ae he]
  exact integral_nonneg (fun q => rank_one_nonneg _)

theorem spectral_instrument_countably_additive (B : ℕ → Set ℝ)
    (hB : ∀ n, MeasurableSet (B n))
    (hd : Pairwise (fun i j => Disjoint (B i) (B j))) (T : FockTraceClass ι) :
    HasSum (fun n => spectralInstrument J (B n) T) (spectralInstrument J (⋃ n, B n) T) :=
  hasSum_integral_iUnion hB hd (L1.integrable_coeFn (spectralReduction J T)).integrableOn

/-- A bounded original observable determines every selective output pairing. -/
theorem spectral_instrument_pairing (B : Set ℝ) (hB : MeasurableSet B)
    (A : FockOperator κ) (T : FockTraceClass ι) :
    boundedPairing A (spectralInstrument J B T)=boundedPairing (spectralOutcomeObservable J B hB A) T :=
  spectral_reduction_pairing J T B hB A

end Instrument

/-- The sharp measure-and-prepare instrument has a positive extension on
every reference type using the same original spectral realization. -/
theorem sharp_selective_all_reference_positive (out : ℝ → FockSpace ℕ)
    (hout : Continuous out) (hn : ∀ q, ‖out q‖=1) (κ : Type)
    (B : Set ℝ) (T : FockTraceClass (ℕ × κ)) (hT : 0 ≤ T.val) :
    let J := preparedSpectralIsometry (positionReferenceIsometry (κ:=κ)) out hout hn
    0 ≤ (spectralInstrument J B T).val := spectral_instrument_positive _ B T hT

/-- Forgetting the outcome yields the same constructed complete channel. -/
theorem sharp_selective_univ (out : ℝ → FockSpace ℕ)
    (hout : Continuous out) (hn : ∀ q, ‖out q‖=1) (κ : Type) (T : FockTraceClass (ℕ × κ)) :
    let J := preparedSpectralIsometry (positionReferenceIsometry (κ:=κ)) out hout hn
    spectralInstrument J Set.univ T=(sharpMeasurePrepare out hout hn).tensor κ T := rfl

end Mukanov.Bosonic

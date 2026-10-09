import Inflation.Bosonic.SharpMeasurePrepare
import Inflation.Bosonic.PositionPVM

/-! The same sharp PVM supplies normalized nonnegative outcome densities on
all actual density inputs. Complex inputs retain complex weights and exact trace. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace Filter Topology FockTraceClass
open scoped ENNReal ComplexOrder

def positionScalarIsometry : FockSpace ℕ →ₗᵢ[ℂ] RealL2 (FockSpace Unit) :=
  (positionReferenceIsometry (κ:=Unit)).comp (fockRightIsometry (ket ()) (ket_norm ()))

lemma position_scalar_ae (x : FockSpace ℕ) :
    (positionScalarIsometry x : ℝ → FockSpace Unit) =ᵐ[volume] fun q => positionAnalysis x q • ket () :=
  position_reference_product_ae x (ket ())

def positionOutcomeDensity : FockTraceClass ℕ →L[ℂ] RealL1 ℂ :=
  (trace.compLpL 1 volume).comp (spectralReduction positionScalarIsometry)

/-- The sharp outcome density is a contraction into L1 on all complex inputs. -/
theorem position_outcome_norm (T : FockTraceClass ℕ) : ‖positionOutcomeDensity T‖ ≤ ‖T‖ := by
  have ht : ‖(trace : FockTraceClass Unit →L[ℂ] ℂ)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro S
    change ‖fockTrace S.val‖ ≤ 1 * fockTraceNorm S.val
    simpa only [one_mul] using norm_fock_trace_le S.val S.property
  have h := (trace : FockTraceClass Unit →L[ℂ] ℂ).norm_compLp_le (spectralReduction positionScalarIsometry T)
  change ‖(trace : FockTraceClass Unit →L[ℂ] ℂ).compLp (spectralReduction positionScalarIsometry T)‖ ≤ ‖T‖
  exact h.trans ((mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans
    (by simpa only [one_mul] using spectral_reduction_norm positionScalarIsometry T))

lemma position_outcome_dyad_ae (x y : FockSpace ℕ) :
    (positionOutcomeDensity (rankOneOp x y) : ℝ → ℂ) =ᵐ[volume] positionDyadWeight x y := by
  change ((trace.compLpL 1 volume) (spectralReduction positionScalarIsometry (rankOneOp x y)) : ℝ → ℂ) =ᵐ[volume] _
  rw [spectral_reduction_dyad]
  filter_upwards [trace.coeFn_compLpL (p:=1) (μ:=volume) (realL2Dyad (positionScalarIsometry x) (positionScalarIsometry y)),
    real_L2_dyad_ae (positionScalarIsometry x) (positionScalarIsometry y),
    position_scalar_ae x,position_scalar_ae y] with q ht hd hx hy
  rw [ht,hd,hx,hy,rankOneOp_trace]
  simp only [inner_smul_left,inner_smul_right,fock_inner_self,ket_norm,one_pow,
    Complex.ofReal_one,mul_one,starRingEnd_apply,positionDyadWeight]

/-- The actual state-weighted outcomes use exactly the original sharp PVM. -/
theorem position_outcome_set_trace (B : Set ℝ) (hB : MeasurableSet B) (T : FockTraceClass ℕ) :
    (∫ q in B, positionOutcomeDensity T q)=boundedPairing (positionPVM B hB) T := by
  have he : (realSetIntegral B).comp positionOutcomeDensity=boundedPairing (positionPVM B hB) := by
    apply trace_map_ext_matrix_units
    intro i j
    simp only [ContinuousLinearMap.comp_apply,real_set_integral_apply,trace_pairing_rank_one_image,
      position_pvm_pairing]
    apply integral_congr_ae
    filter_upwards [(position_outcome_dyad_ae (ket i) (ket j)).filter_mono ae_restrict_le] with q hq
    rw [hq]
    simp only [positionDyadWeight,RCLike.inner_apply,starRingEnd_apply]
  exact congrArg (fun L : FockTraceClass ℕ →L[ℂ] ℂ => L T) he

/-- Normalization is the trace on the entire complex trace-class Banach space. -/
theorem position_outcome_normalization (T : FockTraceClass ℕ) :
    Integrable (fun q : ℝ => positionOutcomeDensity T q) ∧
      (∫ q : ℝ, positionOutcomeDensity T q)=trace T := by
  refine ⟨L1.integrable_coeFn _,?_⟩
  have h := position_outcome_set_trace Set.univ MeasurableSet.univ T
  simp only [Measure.restrict_univ,position_pvm_univ,bounded_pairing_apply,one_mul] at h
  exact h

lemma position_dyad_weight_nonnegative (x : FockSpace ℕ) (q : ℝ) : 0 ≤ positionDyadWeight x x q :=
  mul_star_self_nonneg (positionAnalysis x q)

/-- Positivity comes from the same input's CFC square-root columns and an L1 sum. -/
theorem position_outcome_positive (T : FockTraceClass ℕ) (hT : 0 ≤ T.val) :
    ∀ᵐ q ∂(volume : Measure ℝ), 0 ≤ positionOutcomeDensity T q := by
  let u : ℕ → FockSpace ℕ := fun i => CFC.sqrt T.val (ket i)
  have hS : HasSum (fun i => rankOneOp (u i) (u i)) T := positive_rank_one_hasSum T hT
  have hn : Summable (fun i => ‖u i‖^2) := by
    have h := Complex.reCLM.hasSum (trace.hasSum hS)
    simp only [rankOneOp_trace,fock_inner_self,Complex.reCLM_apply,Complex.ofReal_re] at h
    exact h.summable
  let f : ℕ → RealL1 ℂ := fun i => positionOutcomeDensity (rankOneOp (u i) (u i))
  have hf : Summable (fun i => ‖f i‖) := by
    apply (hn.mul_left ‖positionOutcomeDensity‖).of_nonneg_of_le (fun i => norm_nonneg _)
    intro i
    simpa only [f,rankOneOp_norm,← pow_two] using positionOutcomeDensity.le_opNorm (rankOneOp (u i) (u i))
  have hne : (∑' i, ‖f i‖ₑ) ≠ ∞ := by
    have hnn : Summable (fun i => ‖f i‖₊) := NNReal.summable_coe.mp hf
    exact ENNReal.tsum_coe_ne_top_iff_summable.mpr hnn
  have hL := Lp.hasSum_coeFn_tsum hne
  have he : (∑' i, f i)=positionOutcomeDensity T := (positionOutcomeDensity.hasSum hS).tsum_eq
  rw [he] at hL
  have hall : ∀ᵐ q ∂(volume : Measure ℝ), ∀ i : ℕ, 0 ≤ f i q := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [position_outcome_dyad_ae (u i) (u i)] with q hq
    change 0 ≤ positionOutcomeDensity (rankOneOp (u i) (u i)) q
    rw [hq]
    exact position_dyad_weight_nonnegative _ _
  filter_upwards [hL,hall] with q hq hp
  apply (isClosed_le continuous_const continuous_id).mem_of_tendsto hq
  apply Filter.Eventually.of_forall
  intro s
  exact Finset.sum_nonneg (fun i hi => hp i)

end Inflation.Bosonic

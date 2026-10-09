import Inflation.Bosonic.OutcomePreparation
import Inflation.Bosonic.SpectralTraceMap
import Inflation.Bosonic.SeparableMixtures

/-! Sharp state-weighted outcome maps and arbitrary-reference separability.
The construction uses an L2 isometry and its L1 dyad density, with no bounded
point evaluation or per-outcome bounded Kraus operator. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace Filter Topology FockTraceClass
open scoped ENNReal ComplexOrder

section PreparedMaps
variable {ι κ : Type*}
variable (J : FockSpace ι →ₗᵢ[ℂ] RealL2 (FockSpace κ))
variable (out : ℝ → FockSpace ℕ) (hout : Continuous out) (hn : ∀ q, ‖out q‖=1)
include hout hn

def preparedSpectralIsometry : FockSpace ι →ₗᵢ[ℂ] RealL2 (FockSpace (ℕ × κ)) :=
  (outcomePreparationIsometry out hout hn).comp J

def preparedSpectralMap : FockTraceClass ι →L[ℂ] FockTraceClass (ℕ × κ) :=
  spectralTraceMap (preparedSpectralIsometry J out hout hn)

lemma prepared_spectral_ae (x : FockSpace ι) :
    (preparedSpectralIsometry J out hout hn x : ℝ → FockSpace (ℕ × κ)) =ᵐ[volume]
      fun q => fockProduct (out q) (J x q) :=
  outcome_preparation_ae out hout hn (J x)

lemma prepared_spectral_dyad_integrable (x y : FockSpace ι) :
    Integrable (fun q : ℝ => rankOneOp (fockProduct (out q) (J x q)) (fockProduct (out q) (J y q))) := by
  apply (real_L2_dyad_integrable (preparedSpectralIsometry J out hout hn x)
    (preparedSpectralIsometry J out hout hn y)).congr
  filter_upwards [prepared_spectral_ae J out hout hn x,prepared_spectral_ae J out hout hn y] with q hx hy
  rw [hx,hy]

theorem prepared_spectral_dyad_integral (x y : FockSpace ι) :
    preparedSpectralMap J out hout hn (rankOneOp x y) =
      ∫ q : ℝ, rankOneOp (fockProduct (out q) (J x q)) (fockProduct (out q) (J y q)) := by
  rw [preparedSpectralMap,spectral_trace_map_dyad]
  apply integral_congr_ae
  filter_upwards [prepared_spectral_ae J out hout hn x,prepared_spectral_ae J out hout hn y] with q hx hy
  rw [hx,hy]

theorem prepared_spectral_positive (T : FockTraceClass ι) (hT : 0 ≤ T.val) :
    0 ≤ (preparedSpectralMap J out hout hn T).val := spectral_trace_map_positive _ T hT

theorem prepared_spectral_trace (T : FockTraceClass ι) :
    trace (preparedSpectralMap J out hout hn T)=trace T := spectral_trace_map_trace _ T

/-- Every original input density gives a closed-separable system-reference output. -/
theorem prepared_spectral_separable (T : FockTraceClass ι) (hT : IsDensity T) :
    IsSeparable (preparedSpectralMap J out hout hn T) := by
  apply density_image_mem_of_pure (preparedSpectralMap J out hout hn)
    separable_convex separable_isClosed _ T hT
  intro S hS
  obtain ⟨x,hx,rfl⟩ := hS
  rw [prepared_spectral_dyad_integral]
  apply measurable_normalized_integral {T : FockTraceClass (ℕ × κ) | IsSeparable T}
    separable_convex separable_isClosed _ (prepared_spectral_dyad_integrable J out hout hn x x)
  · simp only [rankOneOp_norm,fock_product_norm,hn,one_mul,← pow_two,
      real_L2_square_integral,J.norm_map,hx,one_pow]
  · filter_upwards [] with q hp
    have hv : J x q ≠ 0 := by
      intro hz
      apply hp
      have hzero : fockProduct (out q) (0 : FockSpace κ)=0 :=
        norm_eq_zero.mp (by simp only [fock_product_norm,norm_zero,mul_zero])
      rw [hz,hzero,rankOneOp_zero_left]
    exact normalized_product_dyad_separable (out q) (J x q) (hn q) hv

/-- The actual operator-valued outcome density is integrable for every complex input. -/
theorem prepared_spectral_all_input_integral (T : FockTraceClass ι) :
    Integrable (fun q : ℝ => spectralReduction (preparedSpectralIsometry J out hout hn) T q) ∧
      preparedSpectralMap J out hout hn T=
        ∫ q : ℝ, spectralReduction (preparedSpectralIsometry J out hout hn) T q :=
  spectral_trace_map_integral _ T

end PreparedMaps
end Inflation.Bosonic

import Inflation.Bosonic.RealL2Multipliers
import Inflation.Bosonic.PositionAnalysis
import Inflation.Bosonic.TensorObservables

/-! Scalar L2 functions embedded into arbitrary original reference fibres. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace Filter Topology
open scoped ENNReal

def realScalarFibreValue {κ : Type*} (f : PositionL2) (y : FockSpace κ) : RealL2 (FockSpace κ) :=
  (ContinuousLinearMap.toSpanSingleton ℂ y).compLp f

lemma real_scalar_fibre_value_ae {κ : Type*} (f : PositionL2) (y : FockSpace κ) :
    (realScalarFibreValue f y : ℝ → FockSpace κ) =ᵐ[volume] fun q => f q • y :=
  (ContinuousLinearMap.toSpanSingleton ℂ y).coeFn_compLp f

lemma real_scalar_fibre_value_add {κ : Type*} (f : PositionL2) (y z : FockSpace κ) :
    realScalarFibreValue f (y+z)=realScalarFibreValue f y+realScalarFibreValue f z := by
  apply Lp.ext
  filter_upwards [real_scalar_fibre_value_ae f (y+z),real_scalar_fibre_value_ae f y,
    real_scalar_fibre_value_ae f z,Lp.coeFn_add (realScalarFibreValue f y) (realScalarFibreValue f z)] with q h1 h2 h3 h4
  simp only [Pi.add_apply] at h4
  rw [h1,h4,h2,h3,smul_add]

lemma real_scalar_fibre_value_smul {κ : Type*} (f : PositionL2) (c : ℂ) (y : FockSpace κ) :
    realScalarFibreValue f (c • y)=c • realScalarFibreValue f y := by
  apply Lp.ext
  filter_upwards [real_scalar_fibre_value_ae f (c • y),real_scalar_fibre_value_ae f y,
    Lp.coeFn_smul c (realScalarFibreValue f y)] with q h1 h2 h3
  simp only [Pi.smul_apply] at h3
  rw [h1,h3,h2,smul_comm]

lemma real_scalar_fibre_value_norm {κ : Type*} (f : PositionL2) (y : FockSpace κ) :
    ‖realScalarFibreValue f y‖ ≤ ‖f‖*‖y‖ := by
  have hn : ‖ContinuousLinearMap.toSpanSingleton ℂ y‖ ≤ ‖y‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg y)
    intro c
    change ‖c • y‖ ≤ ‖y‖*‖c‖
    rw [norm_smul,mul_comm]
  exact ((ContinuousLinearMap.toSpanSingleton ℂ y).norm_compLp_le f).trans
    (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hn (norm_nonneg f))

def realScalarFibre {κ : Type*} (f : PositionL2) : FockSpace κ →L[ℂ] RealL2 (FockSpace κ) :=
  ({toFun := realScalarFibreValue f
    map_add' := real_scalar_fibre_value_add f
    map_smul' := real_scalar_fibre_value_smul f} :
      FockSpace κ →ₗ[ℂ] RealL2 (FockSpace κ)).mkContinuous ‖f‖ (real_scalar_fibre_value_norm f)

lemma real_scalar_fibre_ae {κ : Type*} (f : PositionL2) (y : FockSpace κ) :
    (realScalarFibre f y : ℝ → FockSpace κ) =ᵐ[volume] fun q => f q • y :=
  real_scalar_fibre_value_ae f y

/-- Basis extensionality with an arbitrary Banach codomain. -/
theorem fock_clm_ext_ket {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A B : FockSpace ι →L[ℂ] E) (h : ∀ i, A (ket i)=B (ket i)) : A=B := by
  apply ContinuousLinearMap.ext
  intro x
  have hs : HasSum (fun i => x i • ket i) x := (fockBasis ι).hasSum_repr x
  have hA := A.hasSum hs
  have hB := B.hasSum hs
  simp only [map_smul] at hA hB
  simp only [h] at hA
  exact hA.unique hB

end Inflation.Bosonic

import Inflation.Bosonic.FockTensor
import Inflation.Bosonic.TracePairing
import Mathlib.Analysis.Convex.Topology

/-! Separability is the TRACE-NORM CLOSED real convex hull of normalized
product pure states. The closure includes states without countable product
decompositions. No partial-transpose continuity assumption enters the definition. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

instance fockTraceClassRealNormedSpace {ι : Type*} : NormedSpace ℝ (FockTraceClass ι) :=
  NormedSpace.restrictScalars ℝ ℂ (FockTraceClass ι)

namespace FockTraceClass

@[simp] lemma val_real_smul {ι : Type*} (a : ℝ) (T : FockTraceClass ι) :
    (a • T).val=(a:ℂ) • T.val := rfl

@[simp] lemma real_smul_eq {ι : Type*} (a : ℝ) (T : FockTraceClass ι) :
    a • T=(a:ℂ) • T := rfl

/-- Positivity and normalization on the actual trace-class Banach space. -/
def IsDensity {ι : Type*} (T : FockTraceClass ι) : Prop := 0≤T.val ∧ trace T=1

lemma density_isClosed {ι : Type*} : IsClosed {T : FockTraceClass ι | IsDensity T} := by
  exact (isClosed_le continuous_const toOperator.continuous).inter
    (isClosed_eq trace.continuous continuous_const)

lemma density_convex {ι : Type*} : Convex ℝ {T : FockTraceClass ι | IsDensity T} := by
  intro T hT S hS a b ha hb hab
  constructor
  · change 0≤(a:ℂ) • T.val+(b:ℂ) • S.val
    exact add_nonneg (smul_nonneg (by exact_mod_cast ha) hT.1)
      (smul_nonneg (by exact_mod_cast hb) hS.1)
  · simp only [real_smul_eq,map_add,map_smul,hT.2,hS.2,smul_eq_mul,mul_one]
    exact_mod_cast hab

/-- Every factor has unit norm, and may have infinite support. -/
def productPureStates (ι κ : Type*) : Set (FockTraceClass (ι × κ)) :=
  {T | ∃ x : FockSpace ι, ∃ y : FockSpace κ,
    ‖x‖=1 ∧ ‖y‖=1 ∧ T=rankOneOp (fockProduct x y) (fockProduct x y)}

/-- Full trace-norm closure, not merely finite or countable mixtures. -/
def IsSeparable {ι κ : Type*} (T : FockTraceClass (ι × κ)) : Prop :=
  T ∈ closedConvexHull ℝ (productPureStates ι κ)

lemma separable_isClosed {ι κ : Type*} :
    IsClosed {T : FockTraceClass (ι × κ) | IsSeparable T} := isClosed_closedConvexHull

lemma separable_convex {ι κ : Type*} :
    Convex ℝ {T : FockTraceClass (ι × κ) | IsSeparable T} := convex_closedConvexHull

lemma product_pure_isDensity {ι κ : Type*} {T : FockTraceClass (ι × κ)}
    (h : T ∈ productPureStates ι κ) : IsDensity T := by
  obtain ⟨x,y,hx,hy,rfl⟩ := h
  exact ⟨rank_one_nonneg _,by simp [rankOneOp_trace,fock_inner_self,hx,hy]⟩

lemma product_pure_isSeparable {ι κ : Type*} (x : FockSpace ι) (y : FockSpace κ)
    (hx : ‖x‖=1) (hy : ‖y‖=1) : IsSeparable (rankOneOp (fockProduct x y) (fockProduct x y)) :=
  subset_closedConvexHull ⟨x,y,hx,hy,rfl⟩

theorem separable_isDensity {ι κ : Type*} {T : FockTraceClass (ι × κ)}
    (h : IsSeparable T) : IsDensity T :=
  closedConvexHull_min (fun _ hT=>product_pure_isDensity hT) density_convex density_isClosed h

/-- A continuous linear map that sends every product pure state to a
separable state preserves the ENTIRE closed separable set. This is a derived
extension theorem, not a field declaring separability preservation. -/
theorem map_separable_of_product {ι κ μ ν : Type*}
    (Phi : FockTraceClass (ι × κ) →L[ℂ] FockTraceClass (μ × ν))
    (hPhi : ∀ T ∈ productPureStates ι κ, IsSeparable (Phi T))
    {T : FockTraceClass (ι × κ)} (hT : IsSeparable T) : IsSeparable (Phi T) := by
  let C : Set (FockTraceClass (ι × κ)) := {S | IsSeparable (Phi S)}
  have hc : Convex ℝ C := by
    intro A hA B hB a b ha hb hab
    change IsSeparable (Phi (a • A+b • B))
    simp only [real_smul_eq,map_add,map_smul]
    exact separable_convex hA hB ha hb hab
  have hclosed : IsClosed C := separable_isClosed.preimage Phi.continuous
  exact closedConvexHull_min hPhi hc hclosed hT

/-- Continuous bounded observables extend inequalities to closed separability. -/
theorem separable_bounded_witness_nonneg {ι κ : Type*} (W : FockOperator (ι × κ))
    (hW : ∀ T ∈ productPureStates ι κ, 0≤(boundedPairing W T).re)
    {T : FockTraceClass (ι × κ)} (hT : IsSeparable T) : 0≤(boundedPairing W T).re := by
  let C : Set (FockTraceClass (ι × κ)) := {S | 0≤(boundedPairing W S).re}
  have hc : Convex ℝ C := by
    intro A hA B hB a b ha hb hab
    change 0≤(boundedPairing W (a • A+b • B)).re
    simp only [real_smul_eq,map_add,map_smul,smul_eq_mul,Complex.add_re,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact add_nonneg (mul_nonneg ha hA) (mul_nonneg hb hB)
  have hclosed : IsClosed C :=
    isClosed_le continuous_const (Complex.continuous_re.comp (boundedPairing W).continuous)
  exact closedConvexHull_min hW hc hclosed hT

end FockTraceClass
end Inflation.Bosonic

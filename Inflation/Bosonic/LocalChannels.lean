import Inflation.Bosonic.ProductStates

/-! Operator-level local channels with actual trace-class tensor extensions.
The laws say positivity, trace preservation and literal product compatibility.
They do not assume separability preservation or entanglement breaking. Those
are derived below for the full trace-norm-closed separable set. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal
open FockTraceClass

/-- A Schrödinger local channel and its positive trace-preserving tensor
extensions. Each extension is an actual bounded complex linear trace-class
map. No Gaussian covariance condition or EB implication is a field. -/
structure FockChannel (ι μ : Type) where
  map : FockTraceClass ι →L[ℂ] FockTraceClass μ
  positive : ∀ T : FockTraceClass ι,0≤T.val → 0≤(map T).val
  trace_preserving : ∀ T,trace (map T)=trace T
  tensor : ∀ κ : Type,FockTraceClass (ι × κ) →L[ℂ] FockTraceClass (μ × κ)
  tensor_positive : ∀ (κ : Type) (T : FockTraceClass (ι × κ)),0≤T.val → 0≤(tensor κ T).val
  tensor_trace : ∀ κ T,trace (tensor κ T)=trace T
  tensor_product : ∀ (κ : Type) (y : FockSpace κ) (T : FockTraceClass ι),
    tensor κ (rightProduct y T)=rightProduct y (map T)

namespace FockChannel

lemma map_density {ι μ : Type} (C : FockChannel ι μ) (T : FockTraceClass ι) (hT : IsDensity T) :
    IsDensity (C.map T) := ⟨C.positive T hT.1,(C.trace_preserving T).trans hT.2⟩

lemma tensor_density {ι μ κ : Type} (C : FockChannel ι μ) (T : FockTraceClass (ι × κ))
    (hT : IsDensity T) : IsDensity (C.tensor κ T) :=
  ⟨C.tensor_positive κ T hT.1,(C.tensor_trace κ T).trans hT.2⟩

/-- Preservation of closed separability is proved from local tensor action
and continuity. It is not a post-processing axiom attached to the channel. -/
theorem tensor_preserves_separable {ι μ κ : Type} (C : FockChannel ι μ)
    (T : FockTraceClass (ι × κ)) (hT : IsSeparable T) : IsSeparable (C.tensor κ T) := by
  apply map_separable_of_product (C.tensor κ) _ hT
  intro S hS
  obtain ⟨x,y,hx,hy,rfl⟩ := hS
  rw [← right_product_rankOne,C.tensor_product]
  have hD : IsDensity (rankOneOp x x) := ⟨rank_one_nonneg x,by simp [rankOneOp_trace,hx]⟩
  exact right_product_density_separable y hy _ (C.map_density _ hD)

/-- Composition is literal composition of the Schrödinger maps AND every
reference extension, not composition of declared covariance matrices. -/
def comp {ι μ ν : Type} (D : FockChannel μ ν) (C : FockChannel ι μ) : FockChannel ι ν where
  map := D.map.comp C.map
  positive := fun T hT=>D.positive _ (C.positive T hT)
  trace_preserving := fun T=>(D.trace_preserving (C.map T)).trans (C.trace_preserving T)
  tensor := fun κ=>(D.tensor κ).comp (C.tensor κ)
  tensor_positive := fun κ T hT=>D.tensor_positive κ _ (C.tensor_positive κ T hT)
  tensor_trace := fun κ T=>(D.tensor_trace κ _).trans (C.tensor_trace κ T)
  tensor_product := by
    intro κ y T
    simp only [ContinuousLinearMap.comp_apply,C.tensor_product,D.tensor_product]

/-- All joint input states, all reference types, full closed separability. -/
def IsEntanglementBreaking {ι μ : Type} (C : FockChannel ι μ) : Prop :=
  ∀ (κ : Type) (T : FockTraceClass (ι × κ)), IsDensity T → IsSeparable (C.tensor κ T)

/-- Actual local post-processing cannot restore entanglement transmission. -/
theorem eb_postprocessing {ι μ ν : Type} (D : FockChannel μ ν) (C : FockChannel ι μ)
    (hC : C.IsEntanglementBreaking) : (D.comp C).IsEntanglementBreaking := by
  intro κ T hT
  exact D.tensor_preserves_separable _ (hC κ T hT)

/-- The EB property is also preserved by arbitrary local preprocessing. -/
theorem eb_preprocessing {ι μ ν : Type} (D : FockChannel μ ν) (C : FockChannel ι μ)
    (hD : D.IsEntanglementBreaking) : (D.comp C).IsEntanglementBreaking := by
  intro κ T hT
  exact hD κ (C.tensor κ T) (C.tensor_density T hT)

/-- An actual identity channel witnesses nonemptiness of the interface. -/
def identity (ι : Type) : FockChannel ι ι where
  map := ContinuousLinearMap.id ℂ _
  positive := fun _T hT=>hT
  trace_preserving := fun _=>rfl
  tensor := fun _κ=>ContinuousLinearMap.id ℂ _
  tensor_positive := fun _κ _T hT=>hT
  tensor_trace := fun _ _=>rfl
  tensor_product := fun _ _ _=>rfl

/-- Divisibility requires an actual intermediate local channel and literal
composition at every reference, not an intermediate covariance certificate. -/
def IsCPDivisible {ι : Type} (C : ℝ → FockChannel ι ι) : Prop :=
  ∀ a b : ℝ,a≤b → ∃ D : FockChannel ι ι,C b=D.comp (C a)

theorem eb_revival_not_cpDivisible {ι : Type} (C : ℝ → FockChannel ι ι)
    (a b : ℝ) (hab : a≤b) (ha : (C a).IsEntanglementBreaking)
    (hb : ¬(C b).IsEntanglementBreaking) : ¬IsCPDivisible C := by
  intro hdiv
  obtain ⟨D,hD⟩ := hdiv a b hab
  apply hb
  rw [hD]
  exact eb_postprocessing D (C a) ha

end FockChannel
end Inflation.Bosonic

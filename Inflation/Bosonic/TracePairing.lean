import Inflation.Bosonic.TraceMaps

/-! Cyclicity and continuous bounded-observable pairing on the same CFC
trace-class Banach space. No alternative disconnected nuclear norm is used. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

namespace FockTraceClass

def boundedPairing {ι : Type*} (A : FockOperator ι) : FockTraceClass ι →L[ℂ] ℂ :=
  trace.comp (sandwich A 1)

@[simp] lemma bounded_pairing_apply {ι : Type*} (A : FockOperator ι) (T : FockTraceClass ι) :
    boundedPairing A T=fockTrace (A*T.val) := by
  change fockTrace (((A.comp T.val).comp 1))=fockTrace (A*T.val)
  congr 1

lemma bounded_pairing_bound {ι : Type*} (A : FockOperator ι) (T : FockTraceClass ι) :
    ‖boundedPairing A T‖ ≤ ‖A‖*‖T‖ := by
  rw [bounded_pairing_apply]
  exact fock_trace_pairing_bound A T.val T.property

/-- Full cyclicity for bounded A and arbitrary (not necessarily positive)
trace-class T, derived from the actual rank-one expansion. -/
theorem trace_cyclic {ι : Type*} (A : FockOperator ι) (T : FockTraceClass ι) :
    fockTrace (A*T.val)=fockTrace (T.val*A) := by
  let L := boundedPairing A
  let R : FockTraceClass ι →L[ℂ] ℂ := trace.comp (sandwich 1 A)
  obtain ⟨u,v,hs,hb,hT⟩ := fock_trace_class_nuclear_series T
  have he : ∀ i,L (rankOneOp (u i) (v i))=R (rankOneOp (u i) (v i)) := by
    intro i
    simp only [L,R,boundedPairing,ContinuousLinearMap.comp_apply,sandwich_rankOne,
      ContinuousLinearMap.adjoint_one,ContinuousLinearMap.one_apply,rankOneOp_trace]
    exact (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
  have hL := L.hasSum hT
  have hR := R.hasSum hT
  simp only [he] at hL
  exact hL.unique hR

/-- Trace-norm convergence controls every bounded observable, including
finite-ket partial-transpose witnesses used in closed separability arguments. -/
theorem pairing_tendsto {ι α : Type*} {F : Filter α} {T : α → FockTraceClass ι}
    {S : FockTraceClass ι} (h : Tendsto T F (𝓝 S)) (A : FockOperator ι) :
    Tendsto (fun a=>fockTrace (A*(T a).val)) F (𝓝 (fockTrace (A*S.val))) :=
  (boundedPairing A).continuous.tendsto S |>.comp h

end FockTraceClass
end Inflation.Bosonic

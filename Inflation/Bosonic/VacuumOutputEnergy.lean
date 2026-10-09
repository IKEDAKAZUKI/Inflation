import Inflation.Bosonic.NoisyChannelMoments
import Inflation.Bosonic.RetainedEnvironmentMoments

/-! Finite one-mode output energy from the actual joint vacuum moment law. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
namespace Inflation.Bosonic
open FockTraceClass InnerProductSpace

def jointNumberVacuum : FockDensity (ℕ × ℕ) where
  operator := rankOne ℂ (ket (0,0)) (ket (0,0))
  traceClass := rank_one_trace_class _
  positive := rank_one_nonneg _
  trace_one := by rw [rank_one_trace,ket_norm]; norm_num

lemma joint_number_vacuum_right_product :
    ofDensity jointNumberVacuum = rightProduct (ket (0:ℕ)) numberVacuum := by
  simp only [numberVacuum,right_product_rankOne,fock_product_kets]
  rfl

theorem joint_number_vacuum_energy : HasFiniteFockEnergy jointNumberVacuum.operator := by
  have hd (p : ℕ × ℕ) : fockDiagonal jointNumberVacuum.operator p =
      if p=(0,0) then 1 else 0 := by
    by_cases hp : p=(0,0)
    · subst p
      simp [fockDiagonal,jointNumberVacuum]
    · simp [fockDiagonal,jointNumberVacuum,rankOne_apply,ket_inner,ket_apply,hp,Ne.symm hp]
  have he : (fun p : ℕ × ℕ => fockEnergyWeight p * fockDiagonal jointNumberVacuum.operator p) =
      fun p : ℕ × ℕ => if p=(0,0) then 1 else 0 := by
    funext p
    rw [hd]
    split_ifs with hp <;> simp [hp,fockEnergyWeight]
  rw [HasFiniteFockEnergy,he]
  exact (hasSum_ite_eq (0,0) (1:ℝ)).summable

theorem partial_trace_right_unit_product {ι κ : Type} (y : FockSpace κ) (hy : ‖y‖=1)
    (T : FockTraceClass ι) : partialTrace (rightProduct y T) = T := by
  have h : partialTrace.comp (rightProduct y) = ContinuousLinearMap.id ℂ (FockTraceClass ι) := by
    apply trace_map_ext_matrix_units
    intro i j
    simp only [ContinuousLinearMap.comp_apply,right_product_rankOne,partial_trace_product_dyad,
      inner_self_eq_norm_sq_to_K,hy,one_pow,Complex.ofReal_one,one_smul,ContinuousLinearMap.id_apply]
    norm_num
  exact congrArg (fun F : FockTraceClass ι →L[ℂ] FockTraceClass ι => F T) h

theorem channel_vacuum_output_finite_energy (C : FockChannel ℕ ℕ) (X Y : OnePhaseMatrix)
    (hC : HasJointMomentLaw C X Y) : HasFiniteOneModeEnergy (C.map numberVacuum).val := by
  have he := (hC jointNumberVacuum joint_number_vacuum_energy).1
  have hpos := (C.tensor_density (ofDensity jointNumberVacuum)
    ⟨jointNumberVacuum.positive,jointNumberVacuum.trace_one⟩).1
  have hout : C.tensor ℕ (ofDensity jointNumberVacuum) = rightProduct (ket (0:ℕ)) (C.map numberVacuum) := by
    rw [joint_number_vacuum_right_product,C.tensor_product]
  have h := partial_trace_finite_one_mode_energy
    (C.tensor ℕ (ofDensity jointNumberVacuum)) hpos he
  rw [hout,partial_trace_right_unit_product _ (ket_norm 0)] at h
  exact h

end Inflation.Bosonic

import Inflation.Bosonic.PureLossMomentTransport

/-! The actual finite-energy ladder moments instantiate the general Kraus
transport theorem. No moment rule is assumed as a physical input. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder

lemma loss_chart_ann_system (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) :
    HasSum (lossMomentSummand rho.operator 1 0 (id) (id) (fun _=>1)) (annihilationMean rho he 0) := by
  convert! annihilation_mean_series rho he 0 using 1
  funext p
  rcases p with ⟨m,n⟩
  simp only [lossMomentSummand,photonLoweringWeight,fockLadderWeight,fockOccupation,fockRaise,
    show (1:Fin 2)≠0 by decide,if_true,if_false,id_eq,Nat.add_zero,
    Nat.cast_add,Nat.cast_one,mul_one,one_mul] <;> push_cast <;> ring

lemma loss_chart_ann_reference (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) :
    HasSum (lossMomentSummand rho.operator 0 0 (fun r=>r+1) (id) (fun r=>Real.sqrt ((r:ℝ)+1))) (annihilationMean rho he 1) := by
  convert! annihilation_mean_series rho he 1 using 1
  funext p
  rcases p with ⟨m,n⟩
  simp only [lossMomentSummand,photonLoweringWeight,fockLadderWeight,fockOccupation,fockRaise,
    show (1:Fin 2)≠0 by decide,if_true,if_false,id_eq,Nat.add_zero,
    Nat.cast_add,Nat.cast_one,mul_one,one_mul] <;> push_cast <;> ring

lemma loss_chart_normal_system (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) :
    HasSum (lossMomentSummand rho.operator 1 1 (id) (id) (fun _=>1)) (normalMoment rho he 0 0) := by
  convert! normal_moment_series rho he 0 0 using 1
  funext p
  rcases p with ⟨m,n⟩
  simp only [lossMomentSummand,photonLoweringWeight,fockLadderWeight,fockOccupation,fockRaise,
    show (1:Fin 2)≠0 by decide,if_true,if_false,id_eq,Nat.add_zero,
    Nat.cast_add,Nat.cast_one,mul_one,one_mul] <;> push_cast <;> ring

lemma loss_chart_normal_reference (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) :
    HasSum (lossMomentSummand rho.operator 0 0 (fun r=>r+1) (fun r=>r+1) (fun r=>Real.sqrt ((r:ℝ)+1)^2)) (normalMoment rho he 1 1) := by
  convert! normal_moment_series rho he 1 1 using 1
  funext p
  rcases p with ⟨m,n⟩
  simp only [lossMomentSummand,photonLoweringWeight,fockLadderWeight,fockOccupation,fockRaise,
    show (1:Fin 2)≠0 by decide,if_true,if_false,id_eq,Nat.add_zero,
    Nat.cast_add,Nat.cast_one,mul_one,one_mul] <;> push_cast <;> ring

lemma loss_chart_normal_cross (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) :
    HasSum (lossMomentSummand rho.operator 0 1 (fun r=>r+1) (id) (fun r=>Real.sqrt ((r:ℝ)+1))) (normalMoment rho he 0 1) := by
  convert! normal_moment_series rho he 0 1 using 1
  funext p
  rcases p with ⟨m,n⟩
  simp only [lossMomentSummand,photonLoweringWeight,fockLadderWeight,fockOccupation,fockRaise,
    show (1:Fin 2)≠0 by decide,if_true,if_false,id_eq,Nat.add_zero,
    Nat.cast_add,Nat.cast_one,mul_one,one_mul] <;> push_cast <;> ring

lemma loss_chart_anomalous_system (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) :
    HasSum (lossMomentSummand rho.operator 2 0 (id) (id) (fun _=>1)) (anomalousMoment rho he 0 0) := by
  convert! anomalous_moment_series rho he 0 0 using 1
  funext p
  rcases p with ⟨m,n⟩
  simp only [lossMomentSummand,photonLoweringWeight,fockLadderWeight,fockOccupation,fockRaise,
    show (1:Fin 2)≠0 by decide,if_true,if_false,id_eq,Nat.add_zero,
    Nat.cast_add,Nat.cast_one,mul_one,one_mul] <;> push_cast <;> ring

lemma loss_chart_anomalous_reference (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) :
    HasSum (lossMomentSummand rho.operator 0 0 (fun r=>r+1+1) (id) (fun r=>Real.sqrt ((r:ℝ)+1)*Real.sqrt ((r:ℝ)+1+1))) (anomalousMoment rho he 1 1) := by
  convert! anomalous_moment_series rho he 1 1 using 1
  funext p
  rcases p with ⟨m,n⟩
  simp only [lossMomentSummand,photonLoweringWeight,fockLadderWeight,fockOccupation,fockRaise,
    show (1:Fin 2)≠0 by decide,if_true,if_false,id_eq,Nat.add_zero,
    Nat.cast_add,Nat.cast_one,mul_one,one_mul] <;> push_cast <;> ring

lemma loss_chart_anomalous_cross (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) :
    HasSum (lossMomentSummand rho.operator 1 0 (fun r=>r+1) (id) (fun r=>Real.sqrt ((r:ℝ)+1))) (anomalousMoment rho he 0 1) := by
  convert! anomalous_moment_series rho he 0 1 using 1
  funext p
  rcases p with ⟨m,n⟩
  simp only [lossMomentSummand,photonLoweringWeight,fockLadderWeight,fockOccupation,fockRaise,
    show (1:Fin 2)≠0 by decide,if_true,if_false,id_eq,Nat.add_zero,
    Nat.cast_add,Nat.cast_one,mul_one,one_mul] <;> push_cast <;> ring

theorem pure_loss_ann_system_moment (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (eta : ℝ) (h0 : 0≤eta) (h1 : eta≤1)
    (hf : HasFiniteFockEnergy (pureLossDensity eta h0 h1 rho).operator) :
    let out := pureLossDensity eta h0 h1 rho
    annihilationMean out hf 0=(Real.sqrt eta:ℂ)^(1+0)*(annihilationMean rho he 0) := by
  let out := pureLossDensity eta h0 h1 rho
  have hi := loss_chart_ann_system rho he
  have ho := loss_chart_ann_system out hf
  exact ho.unique (FockTraceClass.pure_loss_moment_series eta h0 h1
    (FockTraceClass.ofDensity rho) 1 0 (id) (id) (fun _=>1) (annihilationMean rho he 0) hi)

theorem pure_loss_ann_reference_moment (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (eta : ℝ) (h0 : 0≤eta) (h1 : eta≤1)
    (hf : HasFiniteFockEnergy (pureLossDensity eta h0 h1 rho).operator) :
    let out := pureLossDensity eta h0 h1 rho
    annihilationMean out hf 1=(Real.sqrt eta:ℂ)^(0+0)*(annihilationMean rho he 1) := by
  let out := pureLossDensity eta h0 h1 rho
  have hi := loss_chart_ann_reference rho he
  have ho := loss_chart_ann_reference out hf
  exact ho.unique (FockTraceClass.pure_loss_moment_series eta h0 h1
    (FockTraceClass.ofDensity rho) 0 0 (fun r=>r+1) (id) (fun r=>Real.sqrt ((r:ℝ)+1)) (annihilationMean rho he 1) hi)

theorem pure_loss_normal_system_moment (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (eta : ℝ) (h0 : 0≤eta) (h1 : eta≤1)
    (hf : HasFiniteFockEnergy (pureLossDensity eta h0 h1 rho).operator) :
    let out := pureLossDensity eta h0 h1 rho
    normalMoment out hf 0 0=(Real.sqrt eta:ℂ)^(1+1)*(normalMoment rho he 0 0) := by
  let out := pureLossDensity eta h0 h1 rho
  have hi := loss_chart_normal_system rho he
  have ho := loss_chart_normal_system out hf
  exact ho.unique (FockTraceClass.pure_loss_moment_series eta h0 h1
    (FockTraceClass.ofDensity rho) 1 1 (id) (id) (fun _=>1) (normalMoment rho he 0 0) hi)

theorem pure_loss_normal_reference_moment (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (eta : ℝ) (h0 : 0≤eta) (h1 : eta≤1)
    (hf : HasFiniteFockEnergy (pureLossDensity eta h0 h1 rho).operator) :
    let out := pureLossDensity eta h0 h1 rho
    normalMoment out hf 1 1=(Real.sqrt eta:ℂ)^(0+0)*(normalMoment rho he 1 1) := by
  let out := pureLossDensity eta h0 h1 rho
  have hi := loss_chart_normal_reference rho he
  have ho := loss_chart_normal_reference out hf
  exact ho.unique (FockTraceClass.pure_loss_moment_series eta h0 h1
    (FockTraceClass.ofDensity rho) 0 0 (fun r=>r+1) (fun r=>r+1) (fun r=>Real.sqrt ((r:ℝ)+1)^2) (normalMoment rho he 1 1) hi)

theorem pure_loss_normal_cross_moment (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (eta : ℝ) (h0 : 0≤eta) (h1 : eta≤1)
    (hf : HasFiniteFockEnergy (pureLossDensity eta h0 h1 rho).operator) :
    let out := pureLossDensity eta h0 h1 rho
    normalMoment out hf 0 1=(Real.sqrt eta:ℂ)^(0+1)*(normalMoment rho he 0 1) := by
  let out := pureLossDensity eta h0 h1 rho
  have hi := loss_chart_normal_cross rho he
  have ho := loss_chart_normal_cross out hf
  exact ho.unique (FockTraceClass.pure_loss_moment_series eta h0 h1
    (FockTraceClass.ofDensity rho) 0 1 (fun r=>r+1) (id) (fun r=>Real.sqrt ((r:ℝ)+1)) (normalMoment rho he 0 1) hi)

theorem pure_loss_anomalous_system_moment (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (eta : ℝ) (h0 : 0≤eta) (h1 : eta≤1)
    (hf : HasFiniteFockEnergy (pureLossDensity eta h0 h1 rho).operator) :
    let out := pureLossDensity eta h0 h1 rho
    anomalousMoment out hf 0 0=(Real.sqrt eta:ℂ)^(2+0)*(anomalousMoment rho he 0 0) := by
  let out := pureLossDensity eta h0 h1 rho
  have hi := loss_chart_anomalous_system rho he
  have ho := loss_chart_anomalous_system out hf
  exact ho.unique (FockTraceClass.pure_loss_moment_series eta h0 h1
    (FockTraceClass.ofDensity rho) 2 0 (id) (id) (fun _=>1) (anomalousMoment rho he 0 0) hi)

theorem pure_loss_anomalous_reference_moment (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (eta : ℝ) (h0 : 0≤eta) (h1 : eta≤1)
    (hf : HasFiniteFockEnergy (pureLossDensity eta h0 h1 rho).operator) :
    let out := pureLossDensity eta h0 h1 rho
    anomalousMoment out hf 1 1=(Real.sqrt eta:ℂ)^(0+0)*(anomalousMoment rho he 1 1) := by
  let out := pureLossDensity eta h0 h1 rho
  have hi := loss_chart_anomalous_reference rho he
  have ho := loss_chart_anomalous_reference out hf
  exact ho.unique (FockTraceClass.pure_loss_moment_series eta h0 h1
    (FockTraceClass.ofDensity rho) 0 0 (fun r=>r+1+1) (id) (fun r=>Real.sqrt ((r:ℝ)+1)*Real.sqrt ((r:ℝ)+1+1)) (anomalousMoment rho he 1 1) hi)

theorem pure_loss_anomalous_cross_moment (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (eta : ℝ) (h0 : 0≤eta) (h1 : eta≤1)
    (hf : HasFiniteFockEnergy (pureLossDensity eta h0 h1 rho).operator) :
    let out := pureLossDensity eta h0 h1 rho
    anomalousMoment out hf 0 1=(Real.sqrt eta:ℂ)^(1+0)*(anomalousMoment rho he 0 1) := by
  let out := pureLossDensity eta h0 h1 rho
  have hi := loss_chart_anomalous_cross rho he
  have ho := loss_chart_anomalous_cross out hf
  exact ho.unique (FockTraceClass.pure_loss_moment_series eta h0 h1
    (FockTraceClass.ofDensity rho) 1 0 (fun r=>r+1) (id) (fun r=>Real.sqrt ((r:ℝ)+1)) (anomalousMoment rho he 0 1) hi)

end Inflation.Bosonic

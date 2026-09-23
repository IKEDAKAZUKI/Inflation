import Mukanov.Bosonic.PureLossSourceCovariance
import Mukanov.Bosonic.ActualPPTCriterion

/-! Independent source-facing v28 contracts. No fourth moment, Gaussianity,
strong unbounded product or globally continuous partial transpose is assumed.
General channel covariance identification remains a visible hypothesis. -/
noncomputable section
namespace Mukanov.PaperSpecV28
open Mukanov.Bosonic InnerProductSpace
open scoped ComplexOrder

def LiteralFiniteEnergy (rho : FockOperator (ℕ × ℕ)) : Prop :=
  Summable (fun p : ℕ × ℕ=>((p.1:ℝ)+p.2+1)*(inner ℂ (ket p) (rho (ket p))).re)

def OriginalWeakCCR : Prop :=
  ∀ (psi : FockSpace (ℕ × ℕ)) (a c : Fin 2 → FockSpace (ℕ × ℕ))
    (R : Phase → FockSpace (ℕ × ℕ)),
    (∀ s,HasAnnihilationImage s psi (a s)) →
    (∀ s,HasCreationImage s psi (c s)) →
    (∀ i,HasQuadratureImage i psi (R i)) →
    ∀ i j,inner ℂ (R i) (R j)-inner ℂ (R j) (R i)=
      Complex.I*(omega4 i j:ℂ)*(‖psi‖:ℂ)^2

theorem originalWeakCCR_checked : OriginalWeakCCR := by
  intro psi a c R ha hc hR i j
  exact weak_fock_ccr a c ha hc R hR i j

def OriginalCanonicalGram : Prop :=
  ∀ (rho : FockDensity (ℕ × ℕ)) (he : LiteralFiniteEnergy rho.operator),
    (fun i j=>fockHSInner (centeredDensityQuadrature rho he i)
      (centeredDensityQuadrature rho he j))=
        (fun i j=>(finiteEnergyCovariance rho he i j:ℂ)+Complex.I*(omega4 i j:ℂ)/2) ∧
    Matrix.PosSemidef (fun i j=>(finiteEnergyCovariance rho he i j:ℂ)+Complex.I*(omega4 i j:ℂ)/2)

theorem originalCanonicalGram_checked : OriginalCanonicalGram := by
  intro rho he
  exact ⟨finite_energy_gram_uncertainty_identity rho he,finite_energy_quantum_uncertainty rho he⟩

def literalPTSign (i : Phase) : ℝ := if i.1=1 ∧ i.2=1 then -1 else 1

def OriginalPositiveBoundedPT : Prop :=
  ∀ (rho : FockDensity (ℕ × ℕ)) (T : FockOperator (ℕ × ℕ)) (d : Phase → ℝ) (V : Mat4),
    LiteralFiniteEnergy rho.operator → HasFockCovariance rho.operator d V →
    (∀ a b c e,inner ℂ (ket (a,c)) (T (ket (b,e)))=
      inner ℂ (ket (a,e)) (rho.operator (ket (b,c)))) → 0≤T →
    IsFockTraceClass T ∧
    HasFockCovariance T (fun i=>literalPTSign i*d i)
      (fun i j=>literalPTSign i*V i j*literalPTSign j) ∧
    Matrix.PosSemidef (fun i j=>((literalPTSign i*V i j*literalPTSign j:ℝ):ℂ)+
      Complex.I*(omega4 i j:ℂ)/2)

theorem originalPositiveBoundedPT_checked : OriginalPositiveBoundedPT := by
  intro rho T d V he hV hPT hp
  exact ⟨positive_existing_pt_trace_class rho T hPT hp,
    positive_pt_covariance_transform rho he T hPT hp hV,
    positive_pt_quantum_uncertainty rho he T hPT hp hV⟩

def literalLossResponse (eta : ℝ) : Mat4 :=
  Matrix.diagonal (fun i : Phase=>if i.1=0 then Real.sqrt eta else 1)

def literalLossNoise (eta : ℝ) : Mat4 :=
  fun i j=>if i=j ∧ i.1=0 then (1-eta)/2 else 0

def OriginalActualLossMoments : Prop :=
  ∀ (rho : FockDensity (ℕ × ℕ)) (eta : ℝ) (h0 : 0≤eta) (h1 : eta≤1)
    (d : Phase → ℝ) (V : Mat4),
    LiteralFiniteEnergy rho.operator → HasFockCovariance rho.operator d V →
    HasFockCovariance (pureLossDensity eta h0 h1 rho).operator
      (fun i=>(if i.1=0 then Real.sqrt eta else 1)*d i)
      (literalLossResponse eta*V*(literalLossResponse eta).transpose+literalLossNoise eta)

theorem originalActualLossMoments_checked : OriginalActualLossMoments := by
  intro rho eta h0 h1 d V he hV
  have h := pure_loss_covariance_action rho he eta h0 h1 hV
  rw [loss_covariance_matrix] at h
  exact h

def OriginalSourceLossEntries : Prop :=
  ∀ (n eta : ℝ) (hn : 0<n) (h0 : 0≤eta) (h1 : eta≤1),
    HasFockCovariance (pureLossDensity eta h0 h1 (sourceTMSV n hn)).operator 0
      (fun i j=>if i.1=j.1 then
        (if i.1=0 then eta*n+1/2 else n+1/2)*(1:Mat2) i.2 j.2
      else Real.sqrt eta*Real.sqrt (n*(n+1))*tmsvZ i.2 j.2)

theorem originalSourceLossEntries_checked : OriginalSourceLossEntries := by
  intro n eta hn h0 h1
  have h := source_tmsv_actual_loss_covariance n eta hn h0 h1
  rw [loss_tmsv_matrix_entries n eta h0] at h
  exact h

/-- General X,Y are not instantiated with an actual channel here: the
same-density source covariance remains an explicit hypothesis. -/
def OriginalActualPPTThreshold : Prop :=
  ∀ (rho : FockDensity (ℕ × ℕ)) (Phi : GaussianChannel1) (n : ℝ)
    (d : Phase → ℝ) (T : FockOperator (ℕ × ℕ)),
    LiteralFiniteEnergy rho.operator → Phi.Physical → 0<n →
    HasFockCovariance rho.operator d (tmsvOutputCovariance Phi.toOneModeGaussianData n) →
    HasReferencePartialTranspose rho.operator T → 0≤T →
      Phi.toOneModeGaussianData.GaussianEBScalar

theorem originalActualPPTThreshold_checked : OriginalActualPPTThreshold := by
  intro rho Phi n d T he hCP hn hV hPT hp
  exact actual_positive_pt_implies_gaussian_threshold rho he Phi hCP hn hV T hPT hp

end Mukanov.PaperSpecV28

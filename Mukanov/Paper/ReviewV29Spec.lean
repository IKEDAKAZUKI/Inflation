import Mukanov.Bosonic.LocalNegativity
import Mukanov.Bosonic.LocalChannelTMSV
import Mukanov.Bosonic.CanonicalPPTWitness

/-! Independent source-facing contracts for review v29. PT existence is
returned rather than supplied. Local transport acts on the same actual
trace-class inputs. No general Gaussian realization or EB converse is assumed. -/
noncomputable section
namespace Mukanov.PaperSpecV29
open Mukanov.Bosonic InnerProductSpace
open scoped ComplexOrder

def OriginalHSReferencePT : Prop :=
  ∀ (A : FockOperator (ℕ × ℕ)) (hA : IsFockHilbertSchmidt A),
    ∃ (B : FockOperator (ℕ × ℕ)) (hB : IsFockHilbertSchmidt B),
      (∀ a b r s,inner ℂ (ket (a,r)) (B (ket (b,s)))=
        inner ℂ (ket (a,s)) (A (ket (b,r)))) ∧
      fockHSNorm B=fockHSNorm A ∧ hsPartialTranspose B hB=A

theorem originalHSReferencePT_checked : OriginalHSReferencePT := by
  intro A hA
  exact ⟨hsPartialTranspose A hA,(hs_partial_transpose_isometry A hA).1,
    hs_partial_transpose_correct A hA,(hs_partial_transpose_isometry A hA).2,
    hs_partial_transpose_involution A hA⟩

def OriginalCanonicalReferencePT : Prop :=
  ∀ T : FockTraceClass (ℕ × ℕ),
    ∃ B : FockOperator (ℕ × ℕ),HasReferencePartialTranspose T.val B ∧
      IsFockHilbertSchmidt B ∧ fockHSNorm B=fockHSNorm T.val ∧
      ‖B‖≤fockHSNorm B ∧ fockHSNorm T.val≤‖T‖

theorem originalCanonicalReferencePT_checked : OriginalCanonicalReferencePT := by
  intro T
  have h := canonical_reference_pt_norm_bounds T
  exact ⟨canonicalReferencePT T,canonical_reference_pt_correct T,
    (canonical_reference_pt_hs T).1,h.2.1,h.1,h.2.2⟩

def OriginalClosedSeparablePT : Prop :=
  ∀ T : FockTraceClass (ℕ × ℕ),FockTraceClass.IsSeparable T →
    0≤canonicalReferencePT T

theorem originalClosedSeparablePT_checked : OriginalClosedSeparablePT :=
  fun T h => separable_canonical_reference_pt_nonneg T h

def OriginalActualWitness : Prop :=
  ∀ (rho : FockDensity (ℕ × ℕ)) (Phi : OneModeGaussianData) (n : ℝ) (d : Phase → ℝ),
    HasFiniteFockEnergy rho.operator → 0<n →
    HasFockCovariance rho.operator d (tmsvOutputCovariance Phi n) →
    0<gaussianWitness Phi → ¬FockTraceClass.IsSeparable (FockTraceClass.ofDensity rho)

theorem originalActualWitness_checked : OriginalActualWitness := by
  intro rho Phi n d he hn hV hw
  exact actual_not_separable_of_gaussian_witness rho he Phi hn hV hw

def OriginalLocalPTTransport : Prop :=
  ∀ (ι μ κ : Type) (C : FockChannel ι μ) (T S : FockTraceClass (ι × κ)),
    HasReferencePartialTranspose T.val S.val →
    HasReferencePartialTranspose (C.tensor κ T).val (C.tensor κ S).val ∧
    canonicalReferencePT (C.tensor κ T)=(C.tensor κ S).val

theorem originalLocalPTTransport_checked : OriginalLocalPTTransport := by
  intro ι μ κ C T S hPT
  exact ⟨C.tensor_partial_transpose T S hPT,C.tensor_canonical_pt_of_trace_class_pair T S hPT⟩

def OriginalLocalNormContraction : Prop :=
  ∀ (ι μ κ : Type) (C : FockChannel ι μ) (T : FockTraceClass (ι × κ)),
    IsSelfAdjoint T.val → IsSelfAdjoint (C.tensor κ T).val ∧ ‖C.tensor κ T‖≤‖T‖

theorem originalLocalNormContraction_checked : OriginalLocalNormContraction :=
  fun _ _ _ C T hT => C.tensor_selfadjoint_contraction T hT

def OriginalSameTMSVOutputPT : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (n : ℝ) (hn : 0<n),
    let rho := C.tensor ℕ (FockTraceClass.ofDensity (sourceTMSV n hn))
    let T := C.tensor ℕ (sourceTMSVTracePT n hn)
    HasReferencePartialTranspose rho.val T.val ∧ IsSelfAdjoint T.val ∧
      FockTraceClass.trace T=1 ∧ 1≤‖T‖ ∧
      ‖T‖≤(1+tmsvParameter n)/(1-tmsvParameter n) ∧
      (Real.log ‖T‖=0 ↔ 0≤canonicalReferencePT rho)

theorem originalSameTMSVOutputPT_checked : OriginalSameTMSVOutputPT := by
  intro C n hn
  have hd := C.source_tmsv_output_pt_domain n hn
  have hb := C.source_tmsv_output_pt_norm_bounds n hn
  exact ⟨hd.2.1,hd.2.2.1,hd.2.2.2,hb.1,hb.2,(C.source_tmsv_output_log_zero_iff n hn).2⟩

def OriginalEBTMSVZeroNecessary : Prop :=
  ∀ (C : FockChannel ℕ ℕ) (n : ℝ) (hn : 0<n),C.IsEntanglementBreaking →
    Real.log ‖C.tensor ℕ (sourceTMSVTracePT n hn)‖=0

theorem originalEBTMSVZeroNecessary_checked : OriginalEBTMSVZeroNecessary := by
  intro C n hn hC
  exact C.eb_source_tmsv_log_zero hC n hn


def OriginalLocalLogNorm : Prop :=
  ∀ (ι μ κ : Type) (C : FockChannel ι μ) (rho T : FockTraceClass (ι × κ)),
    FockTraceClass.IsDensity rho → HasReferencePartialTranspose rho.val T.val →
    HasReferencePartialTranspose (C.tensor κ rho).val (C.tensor κ T).val ∧
    0≤Real.log ‖C.tensor κ T‖ ∧ Real.log ‖C.tensor κ T‖≤Real.log ‖T‖

theorem originalLocalLogNorm_checked : OriginalLocalLogNorm := by
  intro ι μ κ C rho T hr hPT
  exact C.tensor_pt_log_monotone rho T hr hPT

def OriginalCPDivisibleNoRevival : Prop :=
  ∀ (C : ℝ → FockChannel ℕ ℕ) (n : ℝ) (hn : 0<n),
    (FockChannel.IsCPDivisible C →
      Antitone (fun t => Real.log ‖FockChannel.sourceTMSVOutputPT (C t) n hn‖)) ∧
    (∀ a b : ℝ,a≤b →
      Real.log ‖FockChannel.sourceTMSVOutputPT (C a) n hn‖ <
        Real.log ‖FockChannel.sourceTMSVOutputPT (C b) n hn‖ →
      ¬FockChannel.IsCPDivisible C)

theorem originalCPDivisibleNoRevival_checked : OriginalCPDivisibleNoRevival := by
  intro C n hn
  exact ⟨fun hC => FockChannel.source_tmsv_log_antitone_of_cpDivisible C hC n hn,
    fun a b hab hg => FockChannel.source_tmsv_log_growth_not_cpDivisible C a b hab n hn hg⟩

end Mukanov.PaperSpecV29

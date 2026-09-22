import Mukanov.Bosonic.TracePairing
import Mukanov.Bosonic.PureLossDual
import Mukanov.Bosonic.PureLossMixedOutput

/-! Independent v25 contracts. The CFC trace class is a Banach space; the
literal binomial isometry supplies an actual noisy channel and its predual.
The same source TMSV has an actual trace-class PT and finite-ket NPT witness.
General Gaussian output moments and all-reference EB are NOT assumed. -/
namespace Mukanov.PaperSpecV25
open Filter Topology Set InnerProductSpace Bosonic
open scoped ComplexOrder ENNReal

/-- The actual subtype, CFC norm, ideal estimates, trace pairing and finite
rank approximation. There is no disconnected completion or assigned norm. -/
def OriginalTraceClassCore : Prop := ∀ ι : Type,
  CompleteSpace (FockTraceClass ι) ∧
  (∀ T S : FockTraceClass ι,‖T+S‖ ≤ ‖T‖+‖S‖) ∧
  (∀ (A B : FockOperator ι) (T : FockTraceClass ι),
    IsFockTraceClass (A*T.val*B) ∧ fockTraceNorm (A*T.val*B) ≤ ‖A‖*‖T‖*‖B‖) ∧
  (∀ (A : FockOperator ι) (T : FockTraceClass ι),
    ‖fockTrace (A*T.val)‖ ≤ ‖A‖*‖T‖ ∧ fockTrace (A*T.val)=fockTrace (T.val*A)) ∧
  (∀ T : FockTraceClass ι,∃ u v : ι → FockSpace ι,
    Summable (fun i=>‖u i‖*‖v i‖) ∧ (∑' i,‖u i‖*‖v i‖) ≤ ‖T‖ ∧
    Tendsto (fun s : Finset ι=>∑ i∈s,FockTraceClass.rankOneOp (u i) (v i)) atTop (𝓝 T))

theorem originalTraceClassCore_checked : OriginalTraceClassCore := by
  intro ι
  refine ⟨inferInstance,fun T S=>norm_add_le T S,?_,?_,?_⟩
  · intro A B T
    exact fock_trace_class_two_sided_ideal A T.val B T.property
  · intro A T
    exact ⟨fock_trace_pairing_bound A T.val T.property,FockTraceClass.trace_cyclic A T⟩
  · intro T
    obtain ⟨u,v,hs,hb,hT⟩ := fock_trace_class_nuclear_series T
    exact ⟨u,v,hs,hb,hT⟩

/-- The new mixed predicate contains the old pure predicate, without
weakening it, and the same density/mean gives a unique covariance. -/
def OriginalMixedCovarianceExtension : Prop :=
  (∀ rho V,HasPureFockCovariance rho V → HasFockCovariance rho 0 V) ∧
  (∀ rho d V W,HasFockCovariance rho d V → HasFockCovariance rho d W → V=W)

theorem originalMixedCovarianceExtension_checked : OriginalMixedCovarianceExtension :=
  ⟨fun _ _ h=>pure_fock_covariance_is_mixed h,fun _ _ _ _ h1 h2=>mixed_fock_covariance_unique h1 h2⟩

/-- Every reference index type is allowed. The physical binomial action
is written out; the bounded input/output maps are conclusions, not fields
supplied as a channel-realization assumption. -/
def OriginalPureLossChannel : Prop := ∀ (κ : Type) (eta : ℝ),0 ≤ eta → eta ≤ 1 →
  ∃ V : FockSpace (ℕ × κ) →ₗᵢ[ℂ] FockSpace ((ℕ × κ) × ℕ),
  ∃ Phi : FockTraceClass (ℕ × κ) →L[ℂ] FockTraceClass (ℕ × κ),
  ∃ Psi : FockOperator (ℕ × κ) →L[ℂ] FockOperator (ℕ × κ),
    (∀ x a r ell,V x ((a,r),ell)=
      (Real.sqrt (((a+ell).choose ell:ℝ)*eta^a*(1-eta)^ell):ℂ)*x (a+ell,r)) ∧
    Phi=FockTraceClass.partialTrace.comp (FockTraceClass.isometryPush V) ∧
    (∀ T,‖Phi T‖ ≤ ‖T‖ ∧ FockTraceClass.trace (Phi T)=FockTraceClass.trace T ∧
      (0 ≤ T.val → 0 ≤ (Phi T).val)) ∧
    (∀ A T,fockTrace (A*(Phi T).val)=fockTrace (Psi A*T.val)) ∧ (Psi 1=1 ∧ ∀ A,‖Psi A‖ ≤ ‖A‖) ∧
    (∀ d (M : Fin d → Fin d → FockOperator (ℕ × κ)),
      (∀ i j,star (M j i)=M i j) →
      (∀ x : Fin d → FockSpace (ℕ × κ),0 ≤ (∑ i,∑ j,inner ℂ (x i) (M i j (x j))).re) →
      (∀ i j,star (Psi (M j i))=Psi (M i j)) ∧
      (∀ x : Fin d → FockSpace (ℕ × κ),0 ≤ (∑ i,∑ j,inner ℂ (x i) (Psi (M i j) (x j))).re)) ∧
    (∀ (α : Type) (F : Filter α) (A : α → FockOperator (ℕ × κ)) (B : FockOperator (ℕ × κ)),
      (∀ T : FockTraceClass (ℕ × κ),Tendsto (fun a=>fockTrace (A a*T.val)) F
        (𝓝 (fockTrace (B*T.val)))) →
      (∀ T : FockTraceClass (ℕ × κ),Tendsto (fun a=>fockTrace (Psi (A a)*T.val)) F
        (𝓝 (fockTrace (Psi B*T.val)))))

theorem originalPureLossChannel_checked : OriginalPureLossChannel := by
  intro κ eta h0 h1
  refine ⟨pureLossIsometry eta h0 h1,FockTraceClass.pureLoss eta h0 h1,
    pureLossHeisenbergCLM eta h0 h1,?_,rfl,?_,?_,?_,?_,?_⟩
  · intro x a r ell
    simp only [pure_loss_isometry_apply,pureLossWeight,Nat.add_sub_cancel]
  · intro T
    exact ⟨FockTraceClass.pure_loss_norm_le eta h0 h1 T,FockTraceClass.pure_loss_trace eta h0 h1 T,
      FockTraceClass.pure_loss_nonneg eta h0 h1 T⟩
  · exact pure_loss_trace_duality eta h0 h1
  · exact ⟨pure_loss_heisenberg_unital eta h0 h1,pure_loss_heisenberg_norm_le eta h0 h1⟩
  · intro d M hs hp
    exact pure_loss_heisenberg_completely_positive eta h0 h1 d M ⟨hs,hp⟩
  · intro α F A B h
    exact pure_loss_heisenberg_normal eta h0 h1 A F B h

/-- The source n>0 and its SAME actual TMSV density are kept in the output.
The witness is a literal Hilbert vector and the PT is a trace-class operator. -/
def OriginalNoisyTMSVWitness : Prop := ∀ (n eta : ℝ) (hn : 0<n)
  (he0 : 0<eta) (he1 : eta ≤ 1),
  let lam := Real.sqrt (n/(n+1))
  let rho := (pureLossDensity eta he0.le he1 (sourceTMSV n hn)).operator
  ∃ T : FockTraceClass (ℕ × ℕ),
    0 ≤ rho ∧ fockTrace rho=1 ∧ HasReferencePartialTranspose rho T.val ∧
    IsSelfAdjoint T.val ∧ fockTrace T.val=1 ∧
    (inner ℂ ((Real.sqrt eta:ℂ) • ket (0,1)-(lam:ℂ) • ket (1,0))
      (T.val ((Real.sqrt eta:ℂ) • ket (0,1)-(lam:ℂ) • ket (1,0)))).re=
      -(1-lam^2)*eta*lam^2*(1+eta) ∧
    ¬0 ≤ T.val ∧ 0<Real.log (fockTraceNorm T.val) ∧
    (eta<1 → ∀ psi : FockSpace (ℕ × ℕ),rho ≠ rankOne ℂ psi psi)

theorem originalNoisyTMSVWitness_checked : OriginalNoisyTMSVWitness := by
  intro n eta hn he0 he1
  obtain ⟨h0,h1⟩ := tmsv_parameter_range hn
  have hd := FockTraceClass.tmsv_loss_output_domain he0.le he1 h0.le h1
  have hx := FockTraceClass.tmsv_loss_npt_expectation he0.le he1 h0.le h1
  have hp := FockTraceClass.tmsv_loss_npt_log_positive he0 he1 h0 h1
  refine ⟨FockTraceClass.tmsvLossOutputPT eta he0.le he1 (tmsvParameter n) h0.le h1,
    hd.1,hd.2.1,hd.2.2.1,hd.2.2.2.1,hd.2.2.2.2,hx,hp.1,hp.2,?_⟩
  intro he psi
  exact FockTraceClass.tmsv_loss_output_not_rank_one he0 he h0 h1 psi

/-- The two finite preparation cutoffs and both geometric errors refer to
applications of the SAME actual channel, with no renormalization. -/
def OriginalLossTwoCutoffs : Prop := ∀ (eta lam : ℝ) (he0 : 0 ≤ eta) (he1 : eta ≤ 1)
  (h0 : 0 ≤ lam) (h1 : lam<1) (K : ℕ),
    FockTraceClass.trace (FockTraceClass.tmsvLossCutoffInput lam K)=((1-lam^(2*K):ℝ):ℂ) ∧
    HasReferencePartialTranspose
      (FockTraceClass.pureLoss eta he0 he1 (FockTraceClass.tmsvLossCutoffInput lam K)).val
      (FockTraceClass.pureLoss eta he0 he1 (FockTraceClass.tmsvLossCutoffPT lam h0 K)).val ∧
    ‖FockTraceClass.tmsvLossOutput eta he0 he1 lam-
      FockTraceClass.pureLoss eta he0 he1 (FockTraceClass.tmsvLossCutoffInput lam K)‖ ≤ 2*lam^K ∧
    ‖FockTraceClass.tmsvLossOutputPT eta he0 he1 lam h0 h1-
      FockTraceClass.pureLoss eta he0 he1 (FockTraceClass.tmsvLossCutoffPT lam h0 K)‖ ≤
        2*((1+lam)/(1-lam))*lam^K

theorem originalLossTwoCutoffs_checked : OriginalLossTwoCutoffs := by
  intro eta lam he0 he1 h0 h1 K
  exact FockTraceClass.tmsv_loss_two_cutoff_bounds he0 he1 h0 h1 K

/-- All trace-class inputs at both endpoints, and the actual noisy TMSV
PT log-zero test. This does NOT label a finite determinant criterion as EB. -/
def OriginalLossEndpoints : Prop :=
  (∀ (κ : Type) (T : FockTraceClass (ℕ × κ)),FockTraceClass.pureLoss 1 (by norm_num) (by norm_num) T=T) ∧
  (∀ (κ : Type) (T : FockTraceClass (ℕ × κ)) a b r s,
    inner ℂ (ket (a,r)) ((FockTraceClass.pureLoss 0 (by norm_num) (by norm_num) T).val (ket (b,s)))=
      if a=0 ∧ b=0 then ∑' ell : ℕ,inner ℂ (ket (ell,r)) (T.val (ket (ell,s))) else 0) ∧
  (∀ (eta lam : ℝ) (he0 : 0 ≤ eta) (he1 : eta ≤ 1) (h0 : 0<lam) (h1 : lam<1),
    Real.log ‖FockTraceClass.tmsvLossOutputPT eta he0 he1 lam h0.le h1‖=0 ↔ eta=0)

theorem originalLossEndpoints_checked : OriginalLossEndpoints :=
  ⟨fun _ T=>FockTraceClass.pure_loss_one T,
   fun _ T a b r s=>FockTraceClass.pure_loss_zero_coefficient T a b r s,
   fun _ _ he0 he1 h0 h1=>FockTraceClass.tmsv_loss_log_zero_iff he0 he1 h0 h1⟩

end Mukanov.PaperSpecV25

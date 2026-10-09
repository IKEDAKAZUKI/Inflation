import Mukanov.Bosonic.PureLossLocal

/-! Independent source-facing v26 contracts. The separable set is written
again using literal product coordinates and the trace-norm closed convex hull.
Tests of these statements are not counted as a full-paper completion claim. -/
set_option maxHeartbeats 800000
noncomputable section
namespace Mukanov.PaperSpecV26
open Mukanov.Bosonic Mukanov.Bosonic.FockTraceClass
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

def literalProductStates (ι κ : Type) : Set (FockTraceClass (ι × κ)) :=
  {T | ∃ x : FockSpace ι, ∃ y : FockSpace κ, ∃ w : FockSpace (ι × κ),
    ‖x‖=1 ∧ ‖y‖=1 ∧ (∀ i r,w (i,r)=x i*y r) ∧ T.val=rankOne ℂ w w}

def LiteralSeparable {ι κ : Type} (T : FockTraceClass (ι × κ)) : Prop :=
  T ∈ closure (convexHull ℝ (literalProductStates ι κ))

lemma literal_product_states_eq (ι κ : Type) : literalProductStates ι κ=productPureStates ι κ := by
  ext T
  constructor
  · rintro ⟨x,y,w,hx,hy,hw,hT⟩
    have he : w=fockProduct x y := by
      apply lp.ext
      funext p
      exact hw p.1 p.2
    refine ⟨x,y,hx,hy,?_⟩
    apply FockTraceClass.ext
    simpa only [he,rankOneOp_val] using hT
  · rintro ⟨x,y,hx,hy,rfl⟩
    exact ⟨x,y,fockProduct x y,hx,hy,fun _ _=>rfl,rfl⟩

lemma literal_separable_iff {ι κ : Type} (T : FockTraceClass (ι × κ)) :
    LiteralSeparable T ↔ FockTraceClass.IsSeparable T := by
  unfold LiteralSeparable FockTraceClass.IsSeparable
  rw [literal_product_states_eq,closedConvexHull_eq_closure_convexHull]

/-- Bounded PT existence is required, but neither finite reference dimension
nor PT trace-norm continuity nor trace-class PT is assumed for positivity. -/
def OriginalClosedSeparablePPT : Prop :=
  ∀ (ι κ : Type) (rho : FockTraceClass (ι × κ)) (S : FockOperator (ι × κ)),
    LiteralSeparable rho →
    (∀ i j k l,inner ℂ (ket (i,k)) (S (ket (j,l)))=
      inner ℂ (ket (i,l)) (rho.val (ket (j,k)))) →
    0≤S ∧ (IsFockTraceClass S → Real.log (fockTraceNorm S)=0)

theorem originalClosedSeparablePPT_checked : OriginalClosedSeparablePPT := by
  intro ι κ rho S hsep hPT
  have hs := (literal_separable_iff rho).mp hsep
  refine ⟨separable_partial_transpose_nonneg hs hPT,?_⟩
  intro hTC
  exact separable_partial_transpose_log_zero (S:=⟨S,hTC⟩) hs hPT

def OriginalPositiveExpansion : Prop :=
  ∀ (ι : Type) (rho : FockTraceClass ι),0≤rho.val → fockTrace rho.val=1 →
    HasSum (fun i=>rankOneOp (CFC.sqrt rho.val (ket i)) (CFC.sqrt rho.val (ket i))) rho ∧
    HasSum (fun i=>‖CFC.sqrt rho.val (ket i)‖^2) 1 ∧
    rho ∈ closure (convexHull ℝ {T : FockTraceClass ι | ∃ x : FockSpace ι,‖x‖=1 ∧ T=rankOneOp x x})

theorem originalPositiveExpansion_checked : OriginalPositiveExpansion := by
  intro ι rho hp ht
  refine ⟨positive_rank_one_hasSum rho hp,density_square_root_weights rho ⟨hp,ht⟩,?_⟩
  simpa only [closedConvexHull_eq_closure_convexHull,pureStates] using
    density_mem_closedConvexHull_pure rho ⟨hp,ht⟩

def OriginalNoisyAllReferenceEB : Prop :=
  ∀ (eta : ℝ) (he0 : 0≤eta) (he1 : eta≤1),
    (∀ (κ : Type) (rho : FockTraceClass (ℕ × κ)),0≤rho.val → fockTrace rho.val=1 →
      LiteralSeparable (pureLoss eta he0 he1 rho)) ↔ eta=0

theorem originalNoisyAllReferenceEB_checked : OriginalNoisyAllReferenceEB := by
  intro eta he0 he1
  constructor
  · intro h
    apply (pure_loss_all_reference_eb_iff eta he0 he1).mp
    intro κ rho hD
    exact (literal_separable_iff _).mp (h κ rho hD.1 hD.2)
  · rintro rfl
    intro κ rho hp ht
    exact (literal_separable_iff _).mpr (pure_loss_zero_separable rho ⟨hp,ht⟩)

def OriginalSourceZeroEB : Prop :=
  ∀ (n eta : ℝ) (hn : 0<n) (he0 : 0≤eta) (he1 : eta≤1),
    ∃ S : FockTraceClass (ℕ × ℕ),
      HasReferencePartialTranspose (pureLossDensity eta he0 he1 (sourceTMSV n hn)).operator S.val ∧
      IsSelfAdjoint S.val ∧ fockTrace S.val=1 ∧
      (Real.log (fockTraceNorm S.val)=0 ↔
        ∀ (κ : Type) (rho : FockTraceClass (ℕ × κ)),0≤rho.val → fockTrace rho.val=1 →
          LiteralSeparable (pureLoss eta he0 he1 rho))

theorem originalSourceZeroEB_checked : OriginalSourceZeroEB := by
  intro n eta hn he0 he1
  obtain ⟨S,hPT,hsa,htr,hzero⟩ := source_loss_zero_eb n eta hn he0 he1
  refine ⟨S,hPT,hsa,htr,?_⟩
  change Real.log ‖S‖=0 ↔ _
  rw [hzero]
  constructor
  · intro h κ rho hp ht
    exact (literal_separable_iff _).mpr (h κ rho ⟨hp,ht⟩)
  · intro h κ rho hD
    exact (literal_separable_iff _).mp (h κ rho hD.1 hD.2)

def OriginalLocalPostprocessing : Prop :=
  ∀ (ι μ ν : Type) (C : FockChannel ι μ) (D : FockChannel μ ν),
    (∀ (κ : Type) (rho : FockTraceClass (ι × κ)),0≤rho.val → fockTrace rho.val=1 →
      LiteralSeparable (C.tensor κ rho)) →
    ∀ (κ : Type) (rho : FockTraceClass (ι × κ)),0≤rho.val → fockTrace rho.val=1 →
      LiteralSeparable (D.tensor κ (C.tensor κ rho))

theorem originalLocalPostprocessing_checked : OriginalLocalPostprocessing := by
  intro ι μ ν C D hC κ rho hp ht
  apply (literal_separable_iff _).mpr
  exact D.tensor_preserves_separable _ ((literal_separable_iff _).mp (hC κ rho hp ht))

def OriginalConcreteLossRealization : Prop :=
  ∀ (eta : ℝ) (he0 : 0≤eta) (he1 : eta≤1),∃ C : FockChannel ℕ ℕ,
    C.map=pureLossLocal eta he0 he1 ∧
    (∀ (κ : Type) (rho : FockTraceClass (ℕ × κ)),C.tensor κ rho=pureLoss eta he0 he1 rho) ∧
    (∀ (κ : Type) (y : FockSpace κ) (rho : FockTraceClass ℕ),
      C.tensor κ (rightProduct y rho)=rightProduct y (C.map rho)) ∧
    (C.IsEntanglementBreaking ↔ eta=0) ∧
    (0<eta → ¬∃ D : FockChannel ℕ ℕ,
      C=D.comp (pureLossFockChannel 0 (by norm_num) (by norm_num)))

theorem originalConcreteLossRealization_checked : OriginalConcreteLossRealization := by
  intro eta he0 he1
  refine ⟨pureLossFockChannel eta he0 he1,rfl,fun _ _=>rfl,?_,pureLossFockChannel_eb_iff eta he0 he1,?_⟩
  · exact (pureLossFockChannel eta he0 he1).tensor_product
  · intro hp
    exact pure_loss_reset_revival_no_factorization eta hp he1

end Mukanov.PaperSpecV26

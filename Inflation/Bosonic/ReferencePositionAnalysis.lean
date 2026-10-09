import Inflation.Bosonic.RealL2Fibres

/-! The position transform on the original system and every reference type.
A dense tensor synthesis constructs the isometry without a countability
assumption on the external reference space. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace Filter Topology
open scoped ENNReal

variable {κ : Type*}

def positionReferenceExponential (p : ℂ × κ) : FockSpace (ℕ × κ) :=
  fockProduct (exponentialVector p.1) (ket p.2)

def positionReferenceInputSynthesis : ((ℂ × κ) →₀ ℂ) →ₗ[ℂ] FockSpace (ℕ × κ) :=
  Finsupp.linearCombination ℂ positionReferenceExponential

lemma position_reference_input_dense : DenseRange (positionReferenceInputSynthesis (κ:=κ)) := by
  let S := Submodule.span ℂ (Set.range (positionReferenceExponential (κ:=κ)))
  let K := S.topologicalClosure
  have hK : IsClosed (K : Set (FockSpace (ℕ × κ))) := S.isClosed_topologicalClosure
  have hr (r : κ) (x : FockSpace ℕ) : fockRightEmbed (ket r) x ∈ K := by
    refine exponential_synthesis_dense.induction_on x
      (hK.preimage (fockRightEmbed (ket r)).continuous) ?_
    intro a
    simp only [exponentialSynthesis,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]
    apply K.sum_mem
    intro z hz
    apply K.smul_mem
    exact S.le_topologicalClosure (Submodule.subset_span (Set.mem_range_self (z,r)))
  have htop : K=⊤ := by
    apply eq_top_iff.mpr
    intro x hx
    have hs : HasSum (fun p : ℕ × κ => x p • ket p) x := (fockBasis (ℕ × κ)).hasSum_repr x
    apply hK.mem_of_tendsto hs
    apply Filter.Eventually.of_forall
    intro s
    apply K.sum_mem
    rintro ⟨i,r⟩ hp
    apply K.smul_mem
    simpa only [fock_right_embed_apply,fock_product_kets] using hr r (ket i)
  have h : (LinearMap.range (positionReferenceInputSynthesis (κ:=κ))).topologicalClosure = ⊤ := by
    simpa only [positionReferenceInputSynthesis,Finsupp.range_linearCombination] using htop
  rw [denseRange_iff_closure_range]
  change closure (↑(LinearMap.range (positionReferenceInputSynthesis (κ:=κ))) : Set (FockSpace (ℕ × κ))) = Set.univ
  rw [← Submodule.topologicalClosure_coe,h]
  rfl

def positionReferenceKernel (p : ℂ × κ) : RealL2 (FockSpace κ) :=
  realScalarFibre (positionKernelL2 p.1) (ket p.2)

lemma position_reference_kernel_ae (p : ℂ × κ) :
    (positionReferenceKernel p : ℝ → FockSpace κ) =ᵐ[volume] fun q => positionKernel p.1 q • ket p.2 := by
  filter_upwards [real_scalar_fibre_ae (positionKernelL2 p.1) (ket p.2),position_kernel_L2_ae p.1] with q h1 h2
  change realScalarFibre _ _ q = _
  rw [h1,h2]

lemma position_reference_kernel_gram (p r : ℂ × κ) :
    inner ℂ (positionReferenceKernel p) (positionReferenceKernel r) =
      inner ℂ (positionReferenceExponential p) (positionReferenceExponential r) := by
  rw [MeasureTheory.L2.inner_def]
  calc
    _ = (∫ q : ℝ, star (positionKernel p.1 q)*positionKernel r.1 q) * inner ℂ (ket p.2) (ket r.2) := by
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [position_reference_kernel_ae p,position_reference_kernel_ae r] with q h1 h2
      rw [h1,h2,inner_smul_left,inner_smul_right]
      simp only [starRingEnd_apply]
      ring
    _ = _ := by rw [position_kernel_gram]; exact (fock_product_inner _ _ _ _).symm

def positionReferenceOutputSynthesis : ((ℂ × κ) →₀ ℂ) →ₗ[ℂ] RealL2 (FockSpace κ) :=
  Finsupp.linearCombination ℂ positionReferenceKernel

lemma position_reference_synthesis_inner (a b : (ℂ × κ) →₀ ℂ) :
    inner ℂ (positionReferenceOutputSynthesis a) (positionReferenceOutputSynthesis b) =
      inner ℂ (positionReferenceInputSynthesis a) (positionReferenceInputSynthesis b) := by
  simp only [positionReferenceOutputSynthesis,positionReferenceInputSynthesis,
    Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,
    inner_smul_left,inner_smul_right,position_reference_kernel_gram]

lemma position_reference_synthesis_norm (a : (ℂ × κ) →₀ ℂ) :
    ‖positionReferenceOutputSynthesis a‖=‖positionReferenceInputSynthesis a‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ,@norm_eq_sqrt_re_inner ℂ,position_reference_synthesis_inner]

def positionReferenceAnalysis : FockSpace (ℕ × κ) →L[ℂ] RealL2 (FockSpace κ) :=
  positionReferenceOutputSynthesis.extendOfNorm positionReferenceInputSynthesis

lemma position_reference_synthesis (a : (ℂ × κ) →₀ ℂ) :
    positionReferenceAnalysis (positionReferenceInputSynthesis a)=positionReferenceOutputSynthesis a :=
  LinearMap.extendOfNorm_eq (f:=positionReferenceOutputSynthesis) position_reference_input_dense
    ⟨1,fun b => by rw [one_mul,position_reference_synthesis_norm]⟩ a

@[simp] theorem position_reference_exponential (p : ℂ × κ) :
    positionReferenceAnalysis (positionReferenceExponential p)=positionReferenceKernel p := by
  simpa [positionReferenceInputSynthesis,positionReferenceOutputSynthesis] using
    position_reference_synthesis (Finsupp.single p 1)

theorem position_reference_norm (x : FockSpace (ℕ × κ)) : ‖positionReferenceAnalysis x‖=‖x‖ := by
  refine position_reference_input_dense.induction_on x
    (isClosed_eq positionReferenceAnalysis.continuous.norm continuous_norm) ?_
  intro a
  rw [position_reference_synthesis,position_reference_synthesis_norm]

def positionReferenceIsometry : FockSpace (ℕ × κ) →ₗᵢ[ℂ] RealL2 (FockSpace κ) where
  toLinearMap := positionReferenceAnalysis.toLinearMap
  norm_map' := position_reference_norm

lemma position_reference_product_ket (x : FockSpace ℕ) (r : κ) :
    positionReferenceAnalysis (fockProduct x (ket r)) =
      (ContinuousLinearMap.toSpanSingleton ℂ (ket r)).compLp (positionAnalysis x) := by
  refine exponential_synthesis_dense.induction_on x
    (isClosed_eq (positionReferenceAnalysis.continuous.comp (fockRightEmbed (ket r)).continuous)
      (((ContinuousLinearMap.toSpanSingleton ℂ (ket r)).compLpL 2 volume).continuous.comp positionAnalysis.continuous)) ?_
  intro a
  change positionReferenceAnalysis (fockRightEmbed (ket r) (exponentialSynthesis a)) =
    ((ContinuousLinearMap.toSpanSingleton ℂ (ket r)).compLpL 2 volume) (positionAnalysis (exponentialSynthesis a))
  simp only [exponentialSynthesis,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]
  have hgen (z : ℂ) : positionReferenceAnalysis (fockRightEmbed (ket r) (exponentialVector z)) =
      (ContinuousLinearMap.toSpanSingleton ℂ (ket r)).compLp (positionAnalysis (exponentialVector z)) := by
    rw [position_analysis_exponential]
    exact position_reference_exponential (z,r)
  simp only [hgen]
  rfl

/-- The constructed reference transform acts on the same original tensor products. -/
theorem position_reference_product (x : FockSpace ℕ) (y : FockSpace κ) :
    positionReferenceAnalysis (fockProduct x y)=realScalarFibre (positionAnalysis x) y := by
  have he : (positionReferenceAnalysis (κ:=κ)).comp (fockLeftEmbed x)=realScalarFibre (positionAnalysis x) := by
    apply fock_clm_ext_ket
    intro r
    exact position_reference_product_ket x r
  exact congrArg (fun L : FockSpace κ →L[ℂ] RealL2 (FockSpace κ) => L y) he

theorem position_reference_product_ae (x : FockSpace ℕ) (y : FockSpace κ) :
    (positionReferenceAnalysis (fockProduct x y) : ℝ → FockSpace κ) =ᵐ[volume]
      fun q => positionAnalysis x q • y := by
  rw [position_reference_product]
  exact real_scalar_fibre_ae _ _

end Inflation.Bosonic

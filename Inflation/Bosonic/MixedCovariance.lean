import Inflation.Bosonic.NuclearSeries
import Inflation.Bosonic.TMSVQuadratures

/-! Mixed density covariances from actual Hilbert--Schmidt quadrature images.
The pure-state predicate is unchanged and specializes to this general one. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal CStarAlgebra NonUnitalContinuousFunctionalCalculus

def fockHSInner {ι κ : Type*} (A B : FockSpace ι →L[ℂ] FockSpace κ) : ℂ :=
  ∑' i,inner ℂ (A (ket i)) (B (ket i))

lemma hs_inner_eq_trace {ι κ : Type*} (A B : FockSpace ι →L[ℂ] FockSpace κ) :
    fockHSInner A B=fockTrace (A.adjoint.comp B) := by
  simp only [fockHSInner,fockTrace,hs_product_diagonal]

lemma hs_iff_adjoint_product_trace_class {ι κ : Type*}
    (A : FockSpace ι →L[ℂ] FockSpace κ) :
    IsFockHilbertSchmidt A ↔ IsFockTraceClass (A.adjoint.comp A) := by
  have hp : 0≤A.adjoint.comp A :=
    (ContinuousLinearMap.nonneg_iff_isPositive _).mpr (ContinuousLinearMap.isPositive_adjoint_comp_self A)
  simp only [IsFockTraceClass,CFC.abs_of_nonneg _ hp,hs_product_diagonal,fock_inner_self,Complex.ofReal_re]
  rfl

lemma fock_rank_one_hilbert_schmidt {ι : Type*} (u v : FockSpace ι) :
    IsFockHilbertSchmidt (rankOne ℂ u v) := by
  apply (hs_iff_adjoint_product_trace_class _).mpr
  rw [adjoint_rankOne,rankOne_comp_rankOne]
  exact fock_trace_class_smul _ _ (rank_one_trace_class v)

lemma fock_rank_one_hs_inner {ι : Type*} (u v w : FockSpace ι) :
    fockHSInner (rankOne ℂ u w) (rankOne ℂ v w)=inner ℂ u v*(‖w‖^2 : ℂ) := by
  rw [hs_inner_eq_trace,adjoint_rankOne,rankOne_comp_rankOne,
    fock_trace_smul _ _ (rank_one_trace_class w),rank_one_trace]
  norm_cast

lemma fock_rank_one_sqrt {ι : Type*} (psi : FockSpace ι) (hpsi : ‖psi‖=1) :
    CFC.sqrt (rankOne ℂ psi psi)=rankOne ℂ psi psi := by
  rw [CFC.sqrt_eq_iff _ _ (rank_one_nonneg psi) (rank_one_nonneg psi)]
  exact isIdempotentElem_rankOne_self (𝕜:=ℂ) hpsi

lemma quadrature_coefficient_smul (i : Fin 2 × Fin 2) (z : ℂ)
    (psi : FockSpace (ℕ × ℕ)) (p : ℕ × ℕ) :
    quadratureCoefficient i (z • psi) p=z*quadratureCoefficient i psi p := by
  rcases p with ⟨m,n⟩
  cases m <;> cases n <;>
    simp only [quadratureCoefficient,annihilationCoefficient,creationCoefficient,
      lp.coeFn_smul,Pi.smul_apply,smul_eq_mul] <;> split_ifs <;> ring

lemma quadrature_image_smul (i : Fin 2 × Fin 2) (z : ℂ)
    {psi image : FockSpace (ℕ × ℕ)} (h : HasQuadratureImage i psi image) :
    HasQuadratureImage i (z • psi) (z • image) := by
  intro p
  simpa only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,quadrature_coefficient_smul] using congrArg (z*·) (h p)

lemma quadrature_image_unique (i : Fin 2 × Fin 2) {psi u v : FockSpace (ℕ × ℕ)}
    (hu : HasQuadratureImage i psi u) (hv : HasQuadratureImage i psi v) : u=v := by
  apply lp.ext;funext p
  exact (hu p).trans (hv p).symm

/-- Mixed-state second moments. The mean d is real, all centered
quadrature/square-root images are ACTUAL Hilbert--Schmidt operators,
and the Gram entries are attached to the same density rho. -/
def HasFockCovariance (rho : FockOperator (ℕ × ℕ))
    (d : (Fin 2 × Fin 2) → ℝ) (V : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℝ) : Prop :=
  IsFockTraceClass rho ∧ 0≤rho ∧ fockTrace rho=1 ∧
  ∃ F : (Fin 2 × Fin 2) → FockOperator (ℕ × ℕ),
    (∀ i,IsFockHilbertSchmidt (F i)) ∧
    (∀ i k,HasQuadratureImage i (CFC.sqrt rho (ket k))
      ((F i+(d i:ℂ) • CFC.sqrt rho) (ket k))) ∧
    (∀ i,fockHSInner (CFC.sqrt rho) (F i)=0) ∧
    (∀ i j,V i j=(fockHSInner (F i) (F j)).re)

/-- The existing pure covariance is included without weakening its rank-one
requirement or identifying a noisy mixed state with a vector. -/
theorem pure_fock_covariance_is_mixed {rho : FockOperator (ℕ × ℕ)}
    {V : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℝ}
    (h : HasPureFockCovariance rho V) : HasFockCovariance rho 0 V := by
  obtain ⟨psi,R,hrho,hpsi,hR,hmean,hV⟩ := h
  subst rho
  refine ⟨rank_one_trace_class psi,rank_one_nonneg psi,?_,
    fun i=>rankOne ℂ (R i) psi,fun i=>fock_rank_one_hilbert_schmidt _ _,?_,?_,?_⟩
  · rw [rank_one_trace,hpsi]
    norm_num
  · intro i k
    simp only [Pi.zero_apply,Complex.ofReal_zero,zero_smul,add_zero,fock_rank_one_sqrt psi hpsi,
      rankOne_apply]
    exact quadrature_image_smul i (inner ℂ psi (ket k)) (hR i)
  · intro i
    rw [fock_rank_one_sqrt psi hpsi,fock_rank_one_hs_inner,hmean i,zero_mul]
  · intro i j
    rw [fock_rank_one_hs_inner,hpsi]
    simpa using hV i j

/-- The new intrinsic centered images are unique at a fixed density and mean. -/
theorem mixed_centered_images_unique (rho : FockOperator (ℕ × ℕ))
    (d : (Fin 2 × Fin 2) → ℝ) (F G : (Fin 2 × Fin 2) → FockOperator (ℕ × ℕ))
    (hF : ∀ i k,HasQuadratureImage i (CFC.sqrt rho (ket k)) ((F i+(d i:ℂ) • CFC.sqrt rho) (ket k)))
    (hG : ∀ i k,HasQuadratureImage i (CFC.sqrt rho (ket k)) ((G i+(d i:ℂ) • CFC.sqrt rho) (ket k))) :
    F=G := by
  funext i
  apply operator_ext_ket
  intro k
  have hh := quadrature_image_unique i (hF i k) (hG i k)
  simpa only [ContinuousLinearMap.add_apply,add_left_inj] using hh

theorem mixed_fock_covariance_unique {rho : FockOperator (ℕ × ℕ)}
    {d : (Fin 2 × Fin 2) → ℝ} {V W : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℝ}
    (hV : HasFockCovariance rho d V) (hW : HasFockCovariance rho d W) : V=W := by
  obtain ⟨ht,hp,htr,F,hF,hdomF,hmF,hgramF⟩ := hV
  obtain ⟨_,_,_,G,hG,hdomG,hmG,hgramG⟩ := hW
  have he := mixed_centered_images_unique rho d F G hdomF hdomG
  subst G
  funext i j
  exact (hgramF i j).trans (hgramG i j).symm

theorem source_tmsv_mixed_covariance {n : ℝ} (hn : 0<n) :
    HasFockCovariance (sourceTMSV n hn).operator 0 (tmsvActualCovariance n) :=
  pure_fock_covariance_is_mixed (source_tmsv_actual_covariance hn)

end Inflation.Bosonic

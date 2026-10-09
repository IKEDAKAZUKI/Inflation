import Inflation.Bosonic.TraceJordan

/-! Operator norm control and independent two-limit partial-transpose closure. -/

noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal CStarAlgebra NonUnitalContinuousFunctionalCalculus

/-- A unit vector can be included in a complete orthonormal basis. -/
lemma unit_vector_hilbert_basis {ι : Type*} (x : FockSpace ι) (hx : ‖x‖=1) :
    ∃ (w : Set (FockSpace ι)) (b : HilbertBasis w ℂ (FockSpace ι)) (i : w),b i=x := by
  classical
  have horth : Orthonormal ℂ ((↑) : ({x} : Set (FockSpace ι)) → FockSpace ι) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : (i : FockSpace ι)=x := Set.mem_singleton_iff.mp i.property
    have hj : (j : FockSpace ι)=x := Set.mem_singleton_iff.mp j.property
    have hij : i=j := Subtype.ext (hi.trans hj.symm)
    simp only [hij,ite_true,hj,inner_self_eq_norm_sq_to_K,hx,one_pow]
    norm_num
  obtain ⟨w,b,hw,hb⟩ := horth.exists_hilbertBasis_extension
  have hxw : x∈w := hw (by simp)
  exact ⟨w,b,⟨x,hxw⟩,congrFun hb ⟨x,hxw⟩⟩

/-- Positive expectation in ANY unit vector is bounded by the actual trace. -/
theorem positive_unit_expectation_le_trace {ι : Type*} (A : FockOperator ι)
    (hA : 0≤A) (ht : IsFockTraceClass A) (x : FockSpace ι) (hx : ‖x‖=1) :
    (inner ℂ x (A x)).re≤fockTraceNorm A := by
  obtain ⟨w,b,i,hi⟩ := unit_vector_hilbert_basis x hx
  have hb := fock_trace_class_basis_independent b A
  have hs := hb.1.mpr ht
  have he := hb.2 ht
  simp only [CFC.abs_of_nonneg A hA] at hs he
  have hn : ∀ j,0≤(inner ℂ (b j) (A (b j))).re := fun j=>
    ((ContinuousLinearMap.nonneg_iff_isPositive _).mp hA).re_inner_nonneg_right (b j)
  have hle := hs.le_tsum i (fun j _=>hn j)
  simpa only [hi,he] using hle

lemma quadratic_form_real_smul {ι : Type*} (A : FockOperator ι) (r : ℝ) (x : FockSpace ι) :
    (inner ℂ ((r:ℂ) • x) (A ((r:ℂ) • x))).re=r^2*(inner ℂ x (A x)).re := by
  rw [map_smul,inner_smul_left,inner_smul_right]
  simp [Complex.mul_re]
  ring

theorem positive_expectation_le_trace {ι : Type*} (A : FockOperator ι)
    (hA : 0≤A) (ht : IsFockTraceClass A) (x : FockSpace ι) :
    (inner ℂ x (A x)).re≤fockTraceNorm A*‖x‖^2 := by
  by_cases hx : x=0
  · subst x; simp
  have hn : 0<‖x‖ := norm_pos_iff.mpr hx
  let y : FockSpace ι := ((‖x‖⁻¹:ℝ):ℂ) • x
  have hy : ‖y‖=1 := by
    change ‖(((‖x‖⁻¹:ℝ):ℂ) • x)‖=1
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (ne_of_gt hn)]
  have hb := positive_unit_expectation_le_trace A hA ht y hy
  have hxy : x=(‖x‖:ℂ) • y := by
    dsimp only [y]
    rw [smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ (ne_of_gt hn),Complex.ofReal_one,one_smul]
  calc
    (inner ℂ x (A x)).re=(inner ℂ ((‖x‖:ℂ) • y) (A ((‖x‖:ℂ) • y))).re :=
      congrArg (fun z=>(inner ℂ z (A z)).re) hxy
    _ = ‖x‖^2*(inner ℂ y (A y)).re := quadratic_form_real_smul A ‖x‖ y
    _ ≤ ‖x‖^2*fockTraceNorm A := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = _ := mul_comm _ _

/-- The actual trace norm controls the operator norm on its finite domain. -/
theorem fock_operator_norm_le_trace_norm {ι : Type*} (T : FockOperator ι)
    (ht : IsFockTraceClass T) : ‖T‖≤fockTraceNorm T := by
  have hAbs : IsFockTraceClass (CFC.abs T) := by simpa only [IsFockTraceClass,CFC.cfcAbs_cfcAbs] using ht
  have hbound : CFC.abs T≤algebraMap ℝ (FockOperator ι) (fockTraceNorm T) := by
    rw [← sub_nonneg,ContinuousLinearMap.nonneg_iff_isPositive,ContinuousLinearMap.isPositive_def']
    have hI : 0≤algebraMap ℝ (FockOperator ι) (fockTraceNorm T) := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact smul_nonneg (fock_trace_norm_nonneg T) zero_le_one
    refine ⟨hI.isSelfAdjoint.sub (CFC.abs_nonneg T).isSelfAdjoint,?_⟩
    intro x
    have h := positive_expectation_le_trace (CFC.abs T) (CFC.abs_nonneg T) hAbs x
    have he : fockTraceNorm (CFC.abs T)=fockTraceNorm T := by simp only [fockTraceNorm,CFC.cfcAbs_cfcAbs]
    rw [he] at h
    change 0≤(inner ℂ ((algebraMap ℝ (FockOperator ι) (fockTraceNorm T)-CFC.abs T) x) x).re
    rw [ContinuousLinearMap.sub_apply,inner_sub_left,Complex.sub_re]
    have hscalar : (algebraMap ℝ (FockOperator ι) (fockTraceNorm T)) x=(fockTraceNorm T:ℂ) • x := rfl
    have hself : inner ℂ x x=((‖x‖^2 : ℝ):ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    have hsym : (inner ℂ (CFC.abs T x) x).re=(inner ℂ x (CFC.abs T x)).re := by simpa using (inner_re_symm (𝕜:=ℂ) (CFC.abs T x) x)
    rw [hscalar,inner_smul_left,hself,hsym]
    simpa only [Complex.star_def,Complex.conj_ofReal,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using sub_nonneg.mpr h
  have hn := (CStarAlgebra.norm_le_iff_le_algebraMap (CFC.abs T) (fock_trace_norm_nonneg T) (CFC.abs_nonneg T)).mpr hbound
  simpa only [CFC.norm_abs] using hn

/-- Independent convergence of an operator and its reference PT is sufficient.
This is a closed GRAPH statement, not a bounded global PT map. -/
theorem reference_partial_transpose_closed {ι κ α : Type*}
    {F : Filter α} [NeBot F] (T S : α → FockOperator (ι × κ))
    (rho pt : FockOperator (ι × κ)) (hT : Tendsto T F (𝓝 rho)) (hS : Tendsto S F (𝓝 pt))
    (hPT : ∀ a,HasReferencePartialTranspose (T a) (S a)) : HasReferencePartialTranspose rho pt := by
  intro i j k l
  have hleft := ((innerSL ℂ (ket (i,k))).continuous.tendsto (pt (ket (j,l)))).comp
    (((ContinuousLinearMap.apply ℂ (FockSpace (ι × κ)) (ket (j,l))).continuous.tendsto pt).comp hS)
  have hright := ((innerSL ℂ (ket (i,l))).continuous.tendsto (rho (ket (j,k)))).comp
    (((ContinuousLinearMap.apply ℂ (FockSpace (ι × κ)) (ket (j,k))).continuous.tendsto rho).comp hT)
  have heq := hleft.congr' (Filter.Eventually.of_forall (fun a=>hPT a i j k l))
  exact tendsto_nhds_unique heq hright

/-- The TWO trace-norm limits remain separate hypotheses and supply the two
operator limits by the proved domain-safe norm domination. -/
theorem reference_partial_transpose_two_trace_limits {ι κ : Type*}
    (T S : ℕ → FockOperator (ι × κ)) (rho pt : FockOperator (ι × κ))
    (hTdom : ∀ n,IsFockTraceClass (T n-rho)) (hSdom : ∀ n,IsFockTraceClass (S n-pt))
    (hT : Tendsto (fun n=>fockTraceNorm (T n-rho)) atTop (𝓝 0))
    (hS : Tendsto (fun n=>fockTraceNorm (S n-pt)) atTop (𝓝 0))
    (hPT : ∀ n,HasReferencePartialTranspose (T n) (S n)) : HasReferencePartialTranspose rho pt := by
  apply reference_partial_transpose_closed (F:=atTop) T S rho pt _ _ hPT
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun n=>norm_nonneg _) (fun n=>fock_operator_norm_le_trace_norm _ (hTdom n)) hT
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun n=>norm_nonneg _) (fun n=>fock_operator_norm_le_trace_norm _ (hSdom n)) hS

end Inflation.Bosonic

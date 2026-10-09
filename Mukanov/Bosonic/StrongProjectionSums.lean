import Mukanov.Bosonic.PositionPVM

/-! Strong additivity derived from orthogonal projections and their actual
weak sums. The output is Hilbert norm convergence of all finite partial sums. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open InnerProductSpace Filter Topology

/-- Orthogonal vector sums converge strongly when their squared norm sum
and all weak pairings identify the specified limit. -/
theorem orthogonal_hasSum_of_weak {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (f : ι → E) (y : E)
    (ho : Pairwise (fun i j => inner ℂ (f i) (f j)=0))
    (hp : ∀ i, inner ℂ y (f i)=inner ℂ (f i) (f i))
    (hw : HasSum (fun i => inner ℂ y (f i)) (inner ℂ y y)) : HasSum f y := by
  classical
  have hs (s : Finset ι) : inner ℂ (∑ i ∈ s, f i) (∑ i ∈ s, f i) =
      ∑ i ∈ s, inner ℂ y (f i) := by
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [sum_inner,Finset.sum_eq_single j]
    · exact (hp j).symm
    · intro i hi hij
      exact ho hij
    · exact fun hn => (hn hj).elim
  have hreal (i : ι) : (inner ℂ (f i) y).re=(inner ℂ y (f i)).re := by
    rw [← inner_conj_symm y (f i)]
    rfl
  have hnorm (s : Finset ι) : ‖(∑ i ∈ s, f i)-y‖^2 =
      (inner ℂ y y).re-(∑ i ∈ s, inner ℂ y (f i)).re := by
    have hss : ‖∑ i ∈ s, f i‖^2=(∑ i ∈ s, inner ℂ y (f i)).re := by
      rw [← inner_self_eq_norm_sq (𝕜:=ℂ)]
      exact congrArg Complex.re (hs s)
    have hh : (inner ℂ (∑ i ∈ s, f i) y).re=(∑ i ∈ s, inner ℂ y (f i)).re := by
      rw [sum_inner]
      simp only [Complex.re_sum,hreal]
    rw [norm_sub_sq (𝕜:=ℂ),hss,← inner_self_eq_norm_sq (𝕜:=ℂ) y]
    change (∑ i ∈ s, inner ℂ y (f i)).re - 2 * (inner ℂ (∑ i ∈ s, f i) y).re +
      (inner ℂ y y).re = _
    rw [hh]
    ring
  have ht : Tendsto (fun s : Finset ι => ‖(∑ i ∈ s, f i)-y‖^2) atTop (𝓝 0) := by
    simp_rw [hnorm]
    change Tendsto (fun s : Finset ι => ∑ i ∈ s, inner ℂ y (f i)) atTop (𝓝 (inner ℂ y y)) at hw
    have h := (tendsto_const_nhds (x := (inner ℂ y y).re)).sub
      (Complex.continuous_re.continuousAt.tendsto.comp hw)
    simpa only [Function.comp_def,sub_self] using h
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp ht
  have hnormlim : Tendsto (fun s : Finset ι => ‖(∑ i ∈ s, f i)-y‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _),Real.sqrt_zero] using hroot
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnormlim

/-- A sharp PVM with weak countable additivity is strongly countably additive. -/
theorem projection_hasSum_of_weak {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (P : ι → E →L[ℂ] E) (Q : E →L[ℂ] E)
    (hstar : ∀ i, (P i).adjoint=P i) (hid : ∀ i, (P i).comp (P i)=P i)
    (horth : Pairwise (fun i j => (P i).comp (P j)=0))
    (hsub : ∀ i, (P i).comp Q=P i)
    (hweak : ∀ x y, HasSum (fun i => inner ℂ x (P i y)) (inner ℂ x (Q y)))
    (x : E) : HasSum (fun i => P i x) (Q x) := by
  apply orthogonal_hasSum_of_weak (fun i => P i x) (Q x)
  · intro i j hij
    rw [← ContinuousLinearMap.adjoint_inner_right,hstar]
    change inner ℂ x (((P i).comp (P j)) x)=0
    rw [horth hij]
    simp
  · intro i
    have he : inner ℂ (P i x) (Q x)=inner ℂ (P i x) (P i x) := by
      rw [← ContinuousLinearMap.adjoint_inner_right,hstar]
      change inner ℂ x (((P i).comp Q) x)=_
      rw [hsub]
      rw [← ContinuousLinearMap.adjoint_inner_right,hstar]
      change inner ℂ x (P i x)=inner ℂ x (((P i).comp (P i)) x)
      rw [hid]
    have hh := congrArg star he
    simpa only [← starRingEnd_apply,inner_conj_symm] using hh
  · exact hweak (Q x) x

end Mukanov.Bosonic

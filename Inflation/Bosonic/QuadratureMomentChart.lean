import Inflation.Bosonic.LadderMomentChart

/-! The real second-moment chart is derived from actual first-ladder
Hilbert--Schmidt images and the weak vacuum term. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder

lemma creation_hs_diagonal (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (s : Fin 2) :
    fockHSInner (creationOnSqrt rho.operator rho.positive he s)
      (creationOnSqrt rho.operator rho.positive he s)=normalMoment rho he s s+1 := by
  let Q := CFC.sqrt rho.operator
  let A := annihilationOnSqrt rho.operator rho.positive he s
  let C := creationOnSqrt rho.operator rho.positive he s
  have hA := annihilation_on_sqrt_hs rho.operator rho.positive he s
  have hC := creation_on_sqrt_hs rho.operator rho.positive he s
  have hQ := density_sqrt_hs rho
  have hpoint : ∀ k,inner ℂ (C (ket k)) (C (ket k))=
      inner ℂ (A (ket k)) (A (ket k))+inner ℂ (Q (ket k)) (Q (ket k)) := by
    intro k
    simp only [inner_self_eq_norm_sq_to_K]
    exact_mod_cast ladder_norm_difference s
      (annihilation_on_sqrt_domain rho.operator rho.positive he s (ket k))
      (creation_on_sqrt_domain rho.operator rho.positive he s (ket k))
  have hsumA : HasSum (fun k=>inner ℂ (A (ket k)) (A (ket k))) (normalMoment rho he s s) :=
    (hs_inner_summable A A hA hA).hasSum
  have hsumQ : HasSum (fun k=>inner ℂ (Q (ket k)) (Q (ket k))) 1 := by
    have h : HasSum (fun k=>inner ℂ (Q (ket k)) (Q (ket k))) (fockHSInner Q Q) :=
      (hs_inner_summable Q Q hQ hQ).hasSum
    rwa [show fockHSInner Q Q=1 from density_sqrt_hs_inner rho] at h
  have hsum : HasSum (fun k=>inner ℂ (C (ket k)) (C (ket k))) (normalMoment rho he s s+1) := by
    simpa only [hpoint] using hsumA.add hsumQ
  exact ((hs_inner_summable C C hC hC).hasSum :
    HasSum (fun k=>inner ℂ (C (ket k)) (C (ket k))) (fockHSInner C C)).unique hsum

/-- Both same-mode and cross-mode creation forms are derived. -/
theorem creation_hs_moment (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (s t : Fin 2) :
    fockHSInner (creationOnSqrt rho.operator rho.positive he s)
      (creationOnSqrt rho.operator rho.positive he t)=normalMoment rho he t s+
      (if s=t then 1 else 0) := by
  have hcross : fockHSInner (creationOnSqrt rho.operator rho.positive he 0)
      (creationOnSqrt rho.operator rho.positive he 1)=normalMoment rho he 1 0 := by
    apply tsum_congr
    intro k
    exact cross_creation_pairing
      (creation_on_sqrt_domain rho.operator rho.positive he 0 (ket k))
      (creation_on_sqrt_domain rho.operator rho.positive he 1 (ket k))
      (annihilation_on_sqrt_domain rho.operator rho.positive he 1 (ket k))
      (annihilation_on_sqrt_domain rho.operator rho.positive he 0 (ket k))
  have hcross' : fockHSInner (creationOnSqrt rho.operator rho.positive he 1)
      (creationOnSqrt rho.operator rho.positive he 0)=normalMoment rho he 0 1 := by
    rw [fock_hs_inner_conj_symm _ _ (creation_on_sqrt_hs rho.operator rho.positive he 0)
      (creation_on_sqrt_hs rho.operator rho.positive he 1),hcross,
      normal_moment_star rho he 0 1,star_star]
  fin_cases s <;> fin_cases t <;> norm_num
  · exact creation_hs_diagonal rho he 0
  · exact hcross
  · exact hcross'
  · exact creation_hs_diagonal rho he 1

lemma quadrature_hs_columns (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (i : Fin 2 × Fin 2) :
    hsColumns (quadratureOnSqrt rho.operator rho.positive he i)
      (quadrature_on_sqrt_hs rho.operator rho.positive he i)=
    if i.2=0 then ((Real.sqrt 2/2:ℝ):ℂ) •
      (hsColumns (annihilationOnSqrt rho.operator rho.positive he i.1)
        (annihilation_on_sqrt_hs rho.operator rho.positive he i.1)+
       hsColumns (creationOnSqrt rho.operator rho.positive he i.1)
        (creation_on_sqrt_hs rho.operator rho.positive he i.1))
    else (Complex.I*((Real.sqrt 2/2:ℝ):ℂ)) •
      (hsColumns (creationOnSqrt rho.operator rho.positive he i.1)
        (creation_on_sqrt_hs rho.operator rho.positive he i.1)-
       hsColumns (annihilationOnSqrt rho.operator rho.positive he i.1)
        (annihilation_on_sqrt_hs rho.operator rho.positive he i.1)) := by
  apply lp.ext
  funext k
  unfold quadratureOnSqrt
  split_ifs <;> rfl

/-- A scalar algebra lemma; its four pairings are instantiated below with
actual HS columns, not retained as assumptions on a physical covariance. -/
lemma real_quadrature_chart {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a c b d : E) (n m : ℂ) (delta : ℝ)
    (hab : inner ℂ a b=n) (had : inner ℂ a d=star m)
    (hcb : inner ℂ c b=m) (hcd : inner ℂ c d=star n+(delta:ℂ))
    (i j : Fin 2) :
    (inner ℂ (if i=0 then ((Real.sqrt 2/2:ℝ):ℂ) • (a+c)
      else (Complex.I*((Real.sqrt 2/2:ℝ):ℂ)) • (c-a))
      (if j=0 then ((Real.sqrt 2/2:ℝ):ℂ) • (b+d)
      else (Complex.I*((Real.sqrt 2/2:ℝ):ℂ)) • (d-b))).re=
      if i=0 then (if j=0 then n.re+m.re+delta/2 else n.im+m.im)
      else (if j=0 then -n.im+m.im else n.re-m.re+delta/2) := by
  have hr : Real.sqrt 2^2=2 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;> norm_num <;>
    simp only [inner_smul_left,inner_smul_right,inner_add_left,inner_add_right,
      inner_sub_left,inner_sub_right,hab,had,hcb,hcd,map_mul,Complex.conj_ofReal,
      Complex.conj_I,Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.add_re,
      Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,
      Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im] <;> ring_nf <;> simp only [hr] <;> ring_nf <;> rfl

/-- All real uncentered moments are the actual oscillator chart. -/
theorem quadrature_raw_moment_chart (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) (s t b d : Fin 2) :
    (fockHSInner (quadratureOnSqrt rho.operator rho.positive he (s,b))
      (quadratureOnSqrt rho.operator rho.positive he (t,d))).re=
      if b=0 then (if d=0 then (normalMoment rho he s t).re+(anomalousMoment rho he s t).re+
        (if s=t then 1 else 0)/2 else (normalMoment rho he s t).im+(anomalousMoment rho he s t).im)
      else (if d=0 then -(normalMoment rho he s t).im+(anomalousMoment rho he s t).im
        else (normalMoment rho he s t).re-(anomalousMoment rho he s t).re+(if s=t then 1 else 0)/2) := by
  let A := fun s=>hsColumns (annihilationOnSqrt rho.operator rho.positive he s)
    (annihilation_on_sqrt_hs rho.operator rho.positive he s)
  let C := fun s=>hsColumns (creationOnSqrt rho.operator rho.positive he s)
    (creation_on_sqrt_hs rho.operator rho.positive he s)
  have hac : inner ℂ (A s) (C t)=star (anomalousMoment rho he s t) := by
    change fockHSInner (annihilationOnSqrt rho.operator rho.positive he s)
      (creationOnSqrt rho.operator rho.positive he t)=_
    rw [fock_hs_inner_conj_symm _ _ (creation_on_sqrt_hs rho.operator rho.positive he t)
      (annihilation_on_sqrt_hs rho.operator rho.positive he s)]
    exact congrArg star (anomalous_moment_symmetric rho he t s)
  have hcc : inner ℂ (C s) (C t)=star (normalMoment rho he s t)+
      ((if s=t then 1 else 0:ℝ):ℂ) := by
    change fockHSInner (creationOnSqrt rho.operator rho.positive he s)
      (creationOnSqrt rho.operator rho.positive he t)=_
    rw [creation_hs_moment,normal_moment_star rho he s t]
    split_ifs <;> norm_num
  change (inner ℂ (hsColumns _ (quadrature_on_sqrt_hs rho.operator rho.positive he (s,b)))
    (hsColumns _ (quadrature_on_sqrt_hs rho.operator rho.positive he (t,d)))).re=_
  rw [quadrature_hs_columns,quadrature_hs_columns]
  exact real_quadrature_chart (A s) (C s) (A t) (C t) (normalMoment rho he s t)
    (anomalousMoment rho he s t) (if s=t then 1 else 0) rfl hac rfl hcc b d

end Inflation.Bosonic

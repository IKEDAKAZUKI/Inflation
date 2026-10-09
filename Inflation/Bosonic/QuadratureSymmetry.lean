import Inflation.Bosonic.FiniteEnergyQuadratures

/-! Symmetry of the unbounded quadrature graphs follows from actual l2
summation and the vacuum boundary. No formal adjoint identity is assumed. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

/-- Creation and annihilation are adjoint in the quadratic-form domain. -/
theorem ladder_image_pairing (side : Fin 2) {psi phi a b : FockSpace (ℕ × ℕ)}
    (ha : HasAnnihilationImage side psi a) (hb : HasCreationImage side phi b) :
    inner ℂ psi b=inner ℂ a phi := by
  have hleft : HasSum (fun p=>inner ℂ (psi p) (b p)) (inner ℂ psi b) :=
    (lp.summable_inner psi b).hasSum
  have hright : HasSum (fun p=>inner ℂ (a p) (phi p)) (inner ℂ a phi) :=
    (lp.summable_inner a phi).hasSum
  have hzero : ∀ p,p ∉ Set.range (fockRaise side) → inner ℂ (psi p) (b p)=0 := by
    intro p hp
    rw [hb p,creation_coefficient_index,
      if_pos (fock_occupation_zero_of_not_range side p hp),inner_zero_right]
  have hcomp := ((fock_raise_injective side).hasSum_iff hzero).mpr hleft
  have he : ∀ p,inner ℂ (psi (fockRaise side p)) (b (fockRaise side p))=
      inner ℂ (a p) (phi p) := by
    intro p
    have hbc : b (fockRaise side p)=(Real.sqrt ((fockOccupation side p:ℝ)+1):ℂ)*phi p := by
      rw [hb (fockRaise side p),creation_coefficient_index]
      simp only [fock_occupation_raise,Nat.add_eq_zero_iff,one_ne_zero,and_false,
        if_false,fock_lower_raise,Nat.cast_add,Nat.cast_one]
    rw [hbc,ha p,annihilation_coefficient_index]
    change inner ℂ (psi (fockRaise side p))
      ((Real.sqrt ((fockOccupation side p:ℝ)+1):ℂ) • phi p)=
      inner ℂ ((Real.sqrt ((fockOccupation side p:ℝ)+1):ℂ) • psi (fockRaise side p)) (phi p)
    rw [inner_smul_right,inner_smul_left,Complex.conj_ofReal]
  have hs : HasSum (fun p=>inner ℂ (a p) (phi p)) (inner ℂ psi b) := by
    simpa only [Function.comp_def,he] using hcomp
  exact hs.unique hright

lemma quadrature_image_eq (i : Fin 2 × Fin 2) {psi a b q : FockSpace (ℕ × ℕ)}
    (ha : HasAnnihilationImage i.1 psi a) (hb : HasCreationImage i.1 psi b)
    (hq : HasQuadratureImage i psi q) :
    q=if i.2=0 then ((Real.sqrt 2/2:ℝ):ℂ) • (a+b)
      else (Complex.I*((Real.sqrt 2/2:ℝ):ℂ)) • (b-a) := by
  apply lp.ext
  funext p
  rw [hq p]
  unfold quadratureCoefficient
  split_ifs <;> simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    lp.coeFn_add,Pi.add_apply,lp.coeFn_sub,Pi.sub_apply,ha p,hb p]

/-- The expectation is real because of the proven graph pairing. -/
theorem quadrature_image_inner_real (i : Fin 2 × Fin 2) {psi a b q : FockSpace (ℕ × ℕ)}
    (ha : HasAnnihilationImage i.1 psi a) (hb : HasCreationImage i.1 psi b)
    (hq : HasQuadratureImage i psi q) : (inner ℂ psi q).im=0 := by
  rw [quadrature_image_eq i ha hb hq]
  have hpair := ladder_image_pairing i.1 ha hb
  have hconj : inner ℂ a psi=star (inner ℂ psi a) :=
    (inner_conj_symm (𝕜:=ℂ) a psi).symm
  by_cases hi : i.2=0
  · rw [if_pos hi,inner_smul_right,inner_add_right,hpair,hconj]
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.add_im,
      Complex.star_def,Complex.conj_im,add_neg_cancel,mul_zero,zero_mul,add_zero]
  · rw [if_neg hi,inner_smul_right,inner_sub_right,hpair,hconj]
    simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.sub_im,Complex.star_def,
      Complex.conj_re,Complex.conj_im,sub_self,one_mul,zero_mul,mul_zero,sub_zero,
      zero_sub,zero_add,add_zero]

/-- First moments of the actual mixed-state quadrature images are real. -/
theorem quadrature_on_sqrt_mean_real (rho : FockOperator (ℕ × ℕ)) (hp : 0≤rho)
    (ht : IsFockTraceClass rho) (he : HasFiniteFockEnergy rho) (i : Fin 2 × Fin 2) :
    (fockHSInner (CFC.sqrt rho) (quadratureOnSqrt rho hp he i)).im=0 := by
  have hQ : IsFockHilbertSchmidt (CFC.sqrt rho) := by
    simpa only [CFC.abs_of_nonneg rho hp] using (sqrt_abs_hs rho ht).1
  have hs := hs_inner_summable _ _ hQ (quadrature_on_sqrt_hs rho hp he i)
  have hz : ∀ k,(inner ℂ (CFC.sqrt rho (ket k)) (quadratureOnSqrt rho hp he i (ket k))).im=0 := by
    intro k
    exact quadrature_image_inner_real i (annihilation_on_sqrt_domain rho hp he i.1 (ket k))
      (creation_on_sqrt_domain rho hp he i.1 (ket k)) (quadrature_on_sqrt_domain rho hp he i (ket k))
  have h := Complex.imCLM.map_tsum hs
  simpa only [Complex.imCLM_apply,hz,tsum_zero,fockHSInner] using h

end Inflation.Bosonic

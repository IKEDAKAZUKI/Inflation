import Inflation.Bosonic.CovariancePositivity
import Inflation.Symplectic.Omega

/-! Weak oscillator identities on actual l2 graph domains.  All sums below
are absolutely convergent inner-product series. No strong double application
of an unbounded ladder, fourth moment, or compressed CCR is assumed. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder

lemma creation_image_raise (side : Fin 2) {psi c : FockSpace (ℕ × ℕ)}
    (hc : HasCreationImage side psi c) (p : ℕ × ℕ) :
    c (fockRaise side p)=(Real.sqrt ((fockOccupation side p:ℝ)+1):ℂ)*psi p := by
  rw [hc _,creation_coefficient_index]
  simp only [fock_occupation_raise,Nat.add_eq_zero_iff,one_ne_zero,and_false,
    if_false,fock_lower_raise,Nat.cast_add,Nat.cast_one]

lemma creation_image_off_range (side : Fin 2) {psi c : FockSpace (ℕ × ℕ)}
    (hc : HasCreationImage side psi c) (p : ℕ × ℕ)
    (hp : p ∉ Set.range (fockRaise side)) : c p=0 := by
  rw [hc p,creation_coefficient_index,
    if_pos (fock_occupation_zero_of_not_range side p hp)]

/-- The +1 vacuum term is retained on the genuine creation graph. -/
theorem ladder_norm_difference (side : Fin 2) {psi a c : FockSpace (ℕ × ℕ)}
    (ha : HasAnnihilationImage side psi a) (hc : HasCreationImage side psi c) :
    ‖c‖^2=‖a‖^2+‖psi‖^2 := by
  have hC := ((fock_raise_injective side).hasSum_iff
    (f:=fun p=>‖c p‖^2) (fun p hp=>by rw [creation_image_off_range side hc p hp]; simp)).mpr
    (fock_coordinate_square_sum c)
  have hce : ∀ p,‖c (fockRaise side p)‖^2=
      ((fockOccupation side p:ℝ)+1)*‖psi p‖^2 := by
    intro p
    rw [creation_image_raise side hc,norm_mul,mul_pow,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity : 0≤(fockOccupation side p:ℝ)+1)]
  have hae : ∀ p,‖a p‖^2=
      ((fockOccupation side p:ℝ)+1)*‖psi (fockRaise side p)‖^2 := by
    intro p
    rw [ha p,annihilation_coefficient_index,norm_mul,mul_pow,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity : 0≤(fockOccupation side p:ℝ)+1)]
  have hA : HasSum (fun p=>(fockOccupation side p:ℝ)*‖psi p‖^2) (‖a‖^2) := by
    apply ((fock_raise_injective side).hasSum_iff (f:=fun p=>(fockOccupation side p:ℝ)*‖psi p‖^2)
      (fun p hp=>by rw [fock_occupation_zero_of_not_range side p hp]; simp)).mp
    simpa only [Function.comp_def,fock_occupation_raise,Nat.cast_add,Nat.cast_one,hae] using
      fock_coordinate_square_sum a
  have hsum := hA.add (fock_coordinate_square_sum psi)
  have hsum' : HasSum (fun p=>((fockOccupation side p:ℝ)+1)*‖psi p‖^2)
      (‖a‖^2+‖psi‖^2) := by
    convert! hsum using 1
    funext p
    ring
  exact (by simpa only [Function.comp_def,hce] using hC :
    HasSum (fun p=>((fockOccupation side p:ℝ)+1)*‖psi p‖^2) (‖c‖^2)).unique hsum'

/-- Different-mode normal forms commute, proved by the two-coordinate shift. -/
theorem cross_creation_pairing {psi phi c0 c1 a0 a1 : FockSpace (ℕ × ℕ)}
    (hc0 : HasCreationImage 0 psi c0) (hc1 : HasCreationImage 1 phi c1)
    (ha1 : HasAnnihilationImage 1 psi a1) (ha0 : HasAnnihilationImage 0 phi a0) :
    inner ℂ c0 c1=inner ℂ a1 a0 := by
  let shift : ℕ × ℕ → ℕ × ℕ := fun p=>(p.1+1,p.2+1)
  have hinj : Function.Injective shift := by
    intro p q h
    simpa only [shift,Prod.mk.injEq,Nat.add_right_cancel_iff,← Prod.ext_iff] using h
  have hz : ∀ p,p ∉ Set.range shift → inner ℂ (c0 p) (c1 p)=0 := by
    rintro ⟨m,n⟩ hp
    cases m with
    | zero => simp [hc0 _,creationCoefficient]
    | succ m =>
      cases n with
      | zero => simp [hc1 _,creationCoefficient]
      | succ n => exact False.elim (hp ⟨(m,n),rfl⟩)
  have hbase : HasSum (fun p=>inner ℂ (c0 p) (c1 p)) (inner ℂ c0 c1) :=
    (lp.summable_inner c0 c1).hasSum
  have hs := (hinj.hasSum_iff hz).mpr hbase
  have he : ∀ p,inner ℂ (c0 (shift p)) (c1 (shift p))=inner ℂ (a1 p) (a0 p) := by
    rintro ⟨m,n⟩
    simp only [shift,hc0 _,hc1 _,ha1 _,ha0 _,creationCoefficient,annihilationCoefficient,
      ↓reduceIte,show (1:Fin 2)≠0 by decide,if_false]
    simp only [RCLike.inner_apply,map_mul,Complex.conj_ofReal]
    ring
  have hs' : HasSum (fun p=>inner ℂ (a1 p) (a0 p)) (inner ℂ c0 c1) := by
    simpa only [Function.comp_def,he] using hs
  exact hs'.unique (lp.summable_inner a1 a0).hasSum

/-- Anomalous cross forms commute without asking for a0*a1 psi. -/
theorem cross_anomalous_pairing {psi phi c0 c1 a0 a1 : FockSpace (ℕ × ℕ)}
    (hc0 : HasCreationImage 0 psi c0) (hc1 : HasCreationImage 1 psi c1)
    (ha0 : HasAnnihilationImage 0 phi a0) (ha1 : HasAnnihilationImage 1 phi a1) :
    inner ℂ c0 a1=inner ℂ c1 a0 := by
  have hz0 : ∀ p,p ∉ Set.range (fockRaise 0) → inner ℂ (c0 p) (a1 p)=0 := by
    intro p hp
    rw [creation_image_off_range 0 hc0 p hp,inner_zero_left]
  have hz1 : ∀ p,p ∉ Set.range (fockRaise 1) → inner ℂ (c1 p) (a0 p)=0 := by
    intro p hp
    rw [creation_image_off_range 1 hc1 p hp,inner_zero_left]
  have hbase0 : HasSum (fun p=>inner ℂ (c0 p) (a1 p)) (inner ℂ c0 a1) :=
    (lp.summable_inner c0 a1).hasSum
  have hbase1 : HasSum (fun p=>inner ℂ (c1 p) (a0 p)) (inner ℂ c1 a0) :=
    (lp.summable_inner c1 a0).hasSum
  have hs0 := ((fock_raise_injective 0).hasSum_iff hz0).mpr hbase0
  have hs1 := ((fock_raise_injective 1).hasSum_iff hz1).mpr hbase1
  have he : ∀ p,inner ℂ (c0 (fockRaise 0 p)) (a1 (fockRaise 0 p))=
      inner ℂ (c1 (fockRaise 1 p)) (a0 (fockRaise 1 p)) := by
    rintro ⟨m,n⟩
    rw [creation_image_raise 0 hc0,creation_image_raise 1 hc1,ha1 _,ha0 _]
    simp only [fockOccupation,fockRaise,annihilationCoefficient,↓reduceIte,show (1:Fin 2)≠0 by decide,if_false]
    simp only [RCLike.inner_apply,map_mul,Complex.conj_ofReal]
    ring
  have hs0' : HasSum (fun p=>inner ℂ (c1 (fockRaise 1 p)) (a0 (fockRaise 1 p)))
      (inner ℂ c0 a1) := by
    simpa only [Function.comp_def,he] using hs0
  exact hs0'.unique hs1

end Inflation.Bosonic

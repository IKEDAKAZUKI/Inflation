import Mukanov.Bosonic.WeylCommonDomain
import Mukanov.Bosonic.PurificationEnergy

/-! Recover the original coefficient graph from an actual strong Weyl
 derivative. Finite Fock kets provide the separating coefficient tests. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Mukanov.Bosonic
open Filter Topology InnerProductSpace

lemma annihilation_ket_graph (s : Fin 2) (p : ℕ × ℕ) :
    HasAnnihilationImage s (ket p) (creationProbe s p) := by
  intro q
  by_cases hp : fockOccupation s p = 0
  · have hn : p ≠ fockRaise s q := by
      intro h
      have hh := congrArg (fockOccupation s) h
      simp only [hp, fock_occupation_raise] at hh
      omega
    simp only [creationProbe, if_pos hp, lp.coeFn_zero, Pi.zero_apply,
      annihilation_coefficient_index, ket_apply, if_neg hn, mul_zero]
  · have hn : fockOccupation s (fockLower s p) + 1 = fockOccupation s p := by
      simpa only [fock_occupation_raise] using
        congrArg (fockOccupation s) (fock_raise_lower s p hp)
    have hr : (fockOccupation s (fockLower s p) : ℝ) + 1 =
        (fockOccupation s p : ℝ) := by exact_mod_cast hn
    by_cases hq : fockLower s p = q
    · subst q
      simp only [creationProbe, if_neg hp, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, ket_apply, ite_true, mul_one,
        annihilation_coefficient_index, fock_raise_lower s p hp, hr]
    · have hne : p ≠ fockRaise s q := by
        intro h
        apply hq
        rw [h, fock_lower_raise]
      simp only [creationProbe, if_neg hp, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, ket_apply, if_neg hq, mul_zero,
        annihilation_coefficient_index, if_neg hne]

lemma creation_ket_graph (s : Fin 2) (p : ℕ × ℕ) :
    HasCreationImage s (ket p) (annihilationProbe s p) := by
  intro q
  by_cases hq : q = fockRaise s p
  · subst q
    simp only [annihilationProbe, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      ket_apply, ite_true, mul_one, creation_coefficient_index,
      fock_occupation_raise, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      if_false, fock_lower_raise, Nat.cast_add, Nat.cast_one]
  · have hpq : fockRaise s p ≠ q := Ne.symm hq
    rw [creation_coefficient_index]
    by_cases hz : fockOccupation s q = 0
    · simp [annihilationProbe, ket_apply, hpq, hz]
    · have hne : p ≠ fockLower s q := by
        intro h
        apply hq
        rw [h, fock_raise_lower s q hz]
      simp [annihilationProbe, ket_apply, hpq, hz, hne]

lemma quadrature_ket_graph (i : Fin 2 × Fin 2) (p : ℕ × ℕ) :
    HasQuadratureImage i (ket p) (quadratureProbe i p) := by
  intro q
  have ha := annihilation_ket_graph i.1 p q
  have hc := creation_ket_graph i.1 p q
  simp only [quadratureProbe, quadratureCoefficient]
  split_ifs <;> simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    lp.coeFn_add, Pi.add_apply, lp.coeFn_sub, Pi.sub_apply, ha, hc] <;> ring

def quadratureDirection (i : Fin 2 × Fin 2) : JointQuadratureDirection :=
  fun j => if j = i then 1 else 0

lemma quadrature_direction_sum (i : Fin 2 × Fin 2)
    (R : (Fin 2 × Fin 2) → FockSpace (ℕ × ℕ)) :
    (∑ j, (quadratureDirection i j : ℂ) • R j) = R i := by
  simp [quadratureDirection]

/-- Any Hilbert-space strong derivative in one coordinate direction recovers
 the same old unbounded coefficient graph, for an arbitrary Fock vector. -/
theorem quadrature_graph_of_weyl_derivative (i : Fin 2 × Fin 2)
    {y z : FockSpace (ℕ × ℕ)}
    (h : HasDerivAt (fun t : ℝ => jointWeyl (t • quadratureDirection i) y)
      (Complex.I • z) 0) : HasQuadratureImage i y z := by
  intro p
  have hk := joint_weyl_common_generator (quadratureDirection i) (ket p)
    (fun j => quadratureProbe j p) (fun j => quadrature_ket_graph j p)
  rw [quadrature_direction_sum] at hk
  have hn := hk.scomp_of_eq (0 : ℝ) (hasDerivAt_id (0 : ℝ)).neg (by simp)
  have hp := (hasDerivAt_const (0 : ℝ) (ket p)).inner ℂ h
  have hq := hn.inner ℂ (hasDerivAt_const (0 : ℝ) y)
  have hp' : HasDerivAt
      (fun t : ℝ => inner ℂ (ket p) (jointWeyl (t • quadratureDirection i) y))
      (Complex.I * z p) 0 := by
    simpa only [inner_smul_right, ket_inner, inner_zero_left, add_zero] using hp
  have hq' : HasDerivAt
      (fun t : ℝ => inner ℂ (ket p) (jointWeyl (t • quadratureDirection i) y))
      (Complex.I * quadratureCoefficient i y p) 0 := by
    have heq : (fun t : ℝ => inner ℂ (ket p) (jointWeyl (t • quadratureDirection i) y)) =
        (fun t : ℝ => inner ℂ (jointWeyl ((-t) • quadratureDirection i) (ket p)) y) := by
      funext t
      exact joint_weyl_flow_pairing (quadratureDirection i) t (ket p) y
    rw [heq]
    simp only [Function.comp_def, id_eq, neg_smul, one_smul,
      inner_zero_right, zero_add, inner_neg_left, inner_smul_left,
      Complex.conj_I, neg_mul, neg_neg, quadrature_probe_pairing i p y] at hq
    exact hq
  exact mul_left_cancel₀ Complex.I_ne_zero (hp'.unique hq')

end Mukanov.Bosonic

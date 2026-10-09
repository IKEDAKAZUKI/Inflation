import Inflation.Analysis.VolterraConstruction
import Inflation.Symplectic.LocalEvolution
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Algebra.Support

namespace Inflation
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable def intervalClamp (a b t : ℝ) : ℝ := max a (min b t)
noncomputable def intervalPlateau (a b t : ℝ) : ℝ :=
  max 0 (min 1 (min (t-(a-1)) ((b+1)-t)))

theorem intervalClamp_mem {a b : ℝ} (hab : a ≤ b) (t : ℝ) : intervalClamp a b t ∈ Icc a b :=
  ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩

theorem intervalClamp_eq {a b t : ℝ} (ht : t ∈ Icc a b) : intervalClamp a b t = t := by
  simp [intervalClamp,min_eq_right ht.2,max_eq_right ht.1]

theorem intervalPlateau_eq_one {a b t : ℝ} (ht : t ∈ Icc a b) : intervalPlateau a b t = 1 := by
  have h1 : (1:ℝ) ≤ t-(a-1) := by linarith [ht.1]
  have h2 : (1:ℝ) ≤ (b+1)-t := by linarith [ht.2]
  simp only [intervalPlateau,min_eq_left (le_min h1 h2)]
  norm_num

theorem intervalPlateau_compactSupport (a b : ℝ) : HasCompactSupport (intervalPlateau a b) := by
  apply HasCompactSupport.intro (K := Icc (a-1) (b+1)) isCompact_Icc
  intro t ht
  apply max_eq_left
  by_cases hl : t < a-1
  · have hh := (min_le_right (1:ℝ) (min (t-(a-1)) ((b+1)-t))).trans (min_le_left _ _)
    linarith
  · have hr : b+1 < t := by
      by_contra hnot
      apply ht
      exact ⟨le_of_not_gt hl,le_of_not_gt hnot⟩
    have hh := (min_le_right (1:ℝ) (min (t-(a-1)) ((b+1)-t))).trans (min_le_right _ _)
    linarith

/-- This compact-support coefficient equals K on the full finite interval. -/
noncomputable def finiteCoefficient (a b : ℝ) (K : ℝ → Mat4) (t : ℝ) : Mat4 :=
  intervalPlateau a b t • K (intervalClamp a b t)

theorem finiteCoefficient_eq {a b t : ℝ} (K : ℝ → Mat4) (ht : t ∈ Icc a b) :
    finiteCoefficient a b K t = K t := by
  simp [finiteCoefficient,intervalClamp_eq ht,intervalPlateau_eq_one ht]

theorem finiteCoefficient_continuous {a b : ℝ} (hab : a ≤ b) {K : ℝ → Mat4}
    (hK : ContinuousOn K (Icc a b)) : Continuous (finiteCoefficient a b K) := by
  have hp : Continuous (intervalPlateau a b) := by unfold intervalPlateau; fun_prop
  have ht : Continuous (intervalClamp a b) := by unfold intervalClamp; fun_prop
  exact hp.smul (hK.comp_continuous ht (fun t => intervalClamp_mem hab t))

theorem finiteCoefficient_integrable {a b : ℝ} (hab : a ≤ b) {K : ℝ → Mat4}
    (hK : ContinuousOn K (Icc a b)) : Integrable (finiteCoefficient a b K) := by
  have hc := finiteCoefficient_continuous hab hK
  have hs : HasCompactSupport (finiteCoefficient a b K) :=
    (intervalPlateau_compactSupport a b).smul_right
  exact hc.integrable_of_hasCompactSupport hs

theorem finiteCoefficient_hamiltonian {a b : ℝ} (hab : a ≤ b) {K : ℝ → Mat4}
    (hK : ∀ t ∈ Icc a b, (K t).transpose*omega4+omega4*K t=0) (t : ℝ) :
    (finiteCoefficient a b K t).transpose*omega4+omega4*finiteCoefficient a b K t=0 := by
  simp only [finiteCoefficient, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    ← smul_add, hK _ (intervalClamp_mem hab t), smul_zero]

/-- Classical ODE satisfied by the already constructed global Volterra series. -/
theorem volterraSeries_hasDerivAt {L : ℝ → Mat4} (hL : Integrable L) (hc : Continuous L) (x : ℝ) :
    HasDerivAt (fun t => volterraSeries L hL t) (L x*volterraSeries L hL x) x := by
  let Z := volterraSeries L hL
  have hp := volterra_product_integrable hL Z
  have ht := integrable_matrix_tail_hasDerivAt hp
    ((hc.mul Z.continuous).continuousOn (s := Ioi (x-1))) (by linarith : x-1<x)
  have hd := (hasDerivAt_const x (1:Mat4)).sub ht
  have he : (fun y => (1:Mat4)-∫ u in Ioi y,L u*Z u) = (fun y => Z y) :=
    funext (fun y => (volterraSeries_equation L hL y).symm)
  change HasDerivAt (fun y => (1:Mat4)-∫ u in Ioi y,L u*Z u) (0- -(L x*Z x)) x at hd
  rw [he] at hd
  simpa only [neg_neg,zero_add,zero_sub] using hd

/-- Finite-interval propagation is constructed by reusing Volterra. -/
theorem finite_interval_fundamental {a b y : ℝ} (hab : a ≤ b) {K : ℝ → Mat4}
    (hc : ContinuousOn K (Icc a b))
    (hK : ∀ t ∈ Icc a b, (K t).transpose*omega4+omega4*K t=0) :
    ∃ H : ℝ → Mat4, Continuous H ∧ H y=1 ∧
      (∀ t ∈ Ioo a b,HasDerivAt H (K t*H t) t) ∧
      (∀ t,IsPaperSymplectic (H t)) := by
  let L := finiteCoefficient a b K
  have hL : Integrable L := finiteCoefficient_integrable hab hc
  have hLc : Continuous L := finiteCoefficient_continuous hab hc
  let Z := volterraSeries L hL
  have hd : ∀ t, HasDerivAt (fun u => Z u) (L t*Z t) t := volterraSeries_hasDerivAt hL hLc
  have ht : Tendsto (fun t => Z t) atTop (𝓝 (1:Mat4)) :=
    volterra_solution_tendsto_one hL Z (volterraSeries_equation L hL)
  have hs : ∀ t,IsPaperSymplectic (Z t) := by
    intro t
    exact normalized_fundamental_symplectic
      (fun u (_ : u ∈ Ioi (t-1)) => hd u)
      (fun u (_ : u ∈ Ioi (t-1)) => finiteCoefficient_hamiltonian hab hK u)
      ht t (show t ∈ Ioi (t-1) from by change t-1<t; linarith)
  let H := fun t => Z t*(Z y)⁻¹
  refine ⟨H,Z.continuous.mul continuous_const,paperSymplectic_mul_inv (hs y),?_,?_⟩
  · intro t ht
    have hh := (hd t).mul_const ((Z y)⁻¹)
    have he : L t=K t := finiteCoefficient_eq K ⟨ht.1.le,ht.2.le⟩
    simpa only [he,mul_assoc] using hh
  · intro t
    exact paperSymplectic_mul (hs t) (paperSymplectic_inverse (hs y))

end Inflation

import Inflation.Modulation.FourierOrigin
import Inflation.Modulation.LateProjection

/-! The physical adjoint normalization and its removable scaled limit. The
functions containing division by x are used only on the positive half-line. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Filter Topology

 def actualNormalization (r m : ℝ) : ℝ :=
  physicalMassSq r m*physicalFourierJet r m 1 0/r^2

 theorem actualNormalization_eq_derivative (r m : ℝ) (hr : r ≠ 0) :
    HasDerivAt (adjointCurvature r m) (actualNormalization r m) 0 := by
  simpa [adjointCurvatureFirst,actualNormalization] using adjointCurvature_hasDerivAt r m hr 0

 def scaledActualAdjoint (r m x : ℝ) : Row4 :=
  fun i => actualAdjoint r m x i/(if i.2=0 then x else x^2)

 theorem scaledActualAdjoint_formula (r m x : ℝ) (hr : r ≠ 0) (hx : x ≠ 0) :
    scaledActualAdjoint r m x=
      packRow
      ((x*physicalFourierJet r m 2 x+2*physicalFourierJet r m 1 x+
        x*physicalFourierJet r m 0 x+(physicalMassSq r m-2)*(physicalFourierJet r m 0 x/x))/r^2)
      ((-physicalFourierJet r m 3 x-3*(physicalFourierJet r m 2 x/x)-
        physicalFourierJet r m 1 x-physicalFourierJet r m 0 x/x+
        (physicalMassSq r m-2)*((physicalFourierJet r m 0 x-x*physicalFourierJet r m 1 x)/x^3))/r^2)
      (-(2*(physicalFourierJet r m 0 x/x)+physicalFourierJet r m 1 x)/r)
      (-(physicalFourierJet r m 0 x/x)/r) := by
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [scaledActualAdjoint,actualAdjoint,adjointCurvature,adjointCurvatureFirst,
      adjointEntropy,adjointEntropyFirst,legendreTransformValue,packRow]
  all_goals field_simp [hr,hx]
  all_goals ring

 theorem scaledActualAdjoint_limit (r m : ℝ) (hr : r ≠ 0) :
    Tendsto (scaledActualAdjoint r m) (𝓝[>] (0:ℝ))
      (𝓝 (actualNormalization r m • lateLeft r m)) := by
  let B := physicalFourierJet r m
  let M := physicalMassSq r m
  let N := actualNormalization r m
  have hM : M ≠ 0 := (physicalMassSq_pos r m hr).ne'
  have ht : Tendsto (fun x : ℝ => x) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := nhdsWithin_le_nhds
  have hB (n : ℕ) : Tendsto (B n) (𝓝[>] (0:ℝ)) (𝓝 (B n 0)) :=
    ((physicalFourierJet_continuous r m hr n).tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨hq0,hq2⟩ := physicalFourierJet_origin_quotients r m hr
  have hq3 := physicalFourierJet_cubic_quotient r m hr
  let a := fun x => (x*B 2 x+2*B 1 x+x*B 0 x+(M-2)*(B 0 x/x))/r^2
  let b := fun x => (-B 3 x-3*(B 2 x/x)-B 1 x-B 0 x/x+(M-2)*((B 0 x-x*B 1 x)/x^3))/r^2
  let c := fun x => -(2*(B 0 x/x)+B 1 x)/r
  let d := fun x => -(B 0 x/x)/r
  have ha : Tendsto a (𝓝[>] (0:ℝ)) (𝓝 N) := by
    have h := ((((ht.mul (hB 2)).add ((hB 1).const_mul 2)).add
      (ht.mul (hB 0))).add (hq0.const_mul (M-2))).div_const (r^2)
    convert! h using 1
    dsimp [N,actualNormalization,M,B]
    ring
  have hb : Tendsto b (𝓝[>] (0:ℝ)) (𝓝 (N*(m^2/(3*M)))) := by
    have h := (((((hB 3).neg.sub (hq2.const_mul 3)).sub (hB 1)).sub hq0).add
      (hq3.const_mul (M-2))).div_const (r^2)
    have hrel := physicalFourierJet_origin_relation r m hr
    have hn : -B 3 0-3*B 3 0-B 1 0-B 1 0+(M-2)*(-B 3 0/3)=m^2*B 1 0/3 := by
      dsimp [B,M]
      linear_combination -(1/3:ℝ)*hrel
    have hvalue : (-B 3 0-3*B 3 0-B 1 0-B 1 0+(M-2)*(-B 3 0/3))/r^2=
        N*(m^2/(3*M)) := by
      rw [hn]
      dsimp [N,actualNormalization]
      change (m^2*B 1 0/3)/r^2=(M*B 1 0/r^2)*(m^2/(3*M))
      field_simp <;> ring
    rw [← hvalue]
    exact h
  have hc : Tendsto c (𝓝[>] (0:ℝ)) (𝓝 (N*(-3*r/M))) := by
    have h := ((hq0.const_mul 2).add (hB 1)).neg.div_const r
    have hvalue : -(2*B 1 0+B 1 0)/r=N*(-3*r/M) := by
      dsimp [N,actualNormalization]
      change -(2*B 1 0+B 1 0)/r=(M*B 1 0/r^2)*(-3*r/M)
      field_simp <;> ring
    rw [← hvalue]
    exact h
  have hd : Tendsto d (𝓝[>] (0:ℝ)) (𝓝 (N*(-r/M))) := by
    have h := hq0.neg.div_const r
    have hvalue : -B 1 0/r=N*(-r/M) := by
      dsimp [N,actualNormalization]
      change -B 1 0/r=(M*B 1 0/r^2)*(-r/M)
      field_simp <;> ring
    rw [← hvalue]
    exact h
  have hpack : Tendsto (fun x => packRow (a x) (b x) (c x) (d x)) (𝓝[>] (0:ℝ))
      (𝓝 (packRow N (N*(m^2/(3*M))) (N*(-3*r/M)) (N*(-r/M)))) := by
    apply tendsto_pi_nhds.mpr
    rintro ⟨i,j⟩
    fin_cases i <;> fin_cases j
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  have hvalue : packRow N (N*(m^2/(3*M))) (N*(-3*r/M)) (N*(-r/M))=
      actualNormalization r m • lateLeft r m := by
    funext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;>
      simp [packRow,lateLeft,phaseIndex,Pi.smul_apply,smul_eq_mul,N,M]
  rw [hvalue] at hpack
  apply hpack.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (scaledActualAdjoint_formula r m x hr (ne_of_gt hx)).symm

end Inflation.Modulation

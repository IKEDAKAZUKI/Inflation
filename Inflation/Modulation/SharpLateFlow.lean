import Inflation.Modulation.SharpStableDecay
import Inflation.Modulation.CenterTailRate
import Inflation.Modulation.PhysicalPairing

/-! Quantitative convergence of the same physical late row at every strict
subgap exponent, including the repeated-root threshold. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Filter Topology Set Features
open scoped Matrix.Norms.L2Operator

theorem late_solution_sharp_rate (r m g : ℝ) (hr : r ≠ 0)
    (hg0 : 0<g) (hg : g<decayGap r m) (y : ℝ → Row4)
    (hy : LatePerturbedSolution r m y) (c : ℝ)
    (hl : Tendsto y atTop (𝓝 (packRow c 0 0 0))) :
    ∃ C : ℝ,0<C ∧ ∀ t≥0,‖y t-packRow c 0 0 0‖≤C*Real.exp (-g*t) := by
  obtain ⟨Cs,hCs,hs⟩ := late_stable_sharp_rate r m g hr hg0 hg y hy
  obtain ⟨Cc,hCc,hc⟩ := late_center_sharp_rate r m hr y hy c hl
  have hg2 : g<2 := lt_trans hg (lt_of_le_of_lt (decayGap_bounds r m hr).2 (by norm_num))
  refine ⟨Cs+Cc,add_pos hCs hCc,?_⟩
  intro t ht
  have he : Real.exp (-2*t)≤Real.exp (-g*t) := Real.exp_le_exp.mpr (by nlinarith)
  have hcenter := (hc t ht).trans (mul_le_mul_of_nonneg_left he hCc.le)
  have hstable (i : Phase) : ‖stablePart (y t) i‖≤Cs*Real.exp (-g*t) :=
    (norm_le_pi_norm _ i).trans (hs t ht)
  have hmax : Cs*Real.exp (-g*t)≤(Cs+Cc)*Real.exp (-g*t) := by nlinarith [Real.exp_pos (-g*t)]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  rintro ⟨i,j⟩
  fin_cases i <;> fin_cases j
  · change |y t (0,0)-c|≤_
    nlinarith [Real.exp_pos (-g*t)]
  · have hh := hstable (0,1)
    simpa [Pi.sub_apply,stablePart,packRow,sub_zero] using!
      hh.trans hmax
  · have hh := hstable (1,0)
    simpa [Pi.sub_apply,stablePart,packRow,sub_zero] using!
      hh.trans hmax
  · have hh := hstable (1,1)
    simpa [Pi.sub_apply,stablePart,packRow,sub_zero] using!
      hh.trans hmax

theorem physical_late_column_sharp_rate (r m g : ℝ) (hr : r ≠ 0)
    (hg0 : 0<g) (hg : g<decayGap r m) (W : ℝ → Mat4)
    (hW : NormalizedPhysicalFlow r m W) (j : Phase) (c : ℝ)
    (hc : Tendsto (physicalLateColumn W j) atTop (𝓝 (packRow c 0 0 0))) :
    ∃ C : ℝ,0<C ∧ ∀ t≥0,‖physicalLateColumn W j t-packRow c 0 0 0‖≤C*Real.exp (-g*t) := by
  let y := fun s => lateCoordinates r m (physicalLateColumn W j s)
  have hy : LatePerturbedSolution r m y := fun s _ =>
    lateCoordinates_hasDerivAt r m hr (physicalLateColumn W j) s
      (physicalLateColumn_hasDerivAt r m W hW j s)
  have hl : Tendsto y atTop (𝓝 (packRow c 0 0 0)) := by
    have h := ((lateCoordinatesLinear r m).toContinuousLinearMap.continuous.tendsto (packRow c 0 0 0)).comp hc
    simpa [Function.comp_def,lateCoordinatesLinear,lateCoordinates,packRow,y] using! h
  obtain ⟨C,hC,hb⟩ := late_solution_sharp_rate r m g hr hg0 hg y hy c hl
  let A := (inverseLateCoordinatesLinear r m).toContinuousLinearMap
  refine ⟨(‖A‖+1)*C,by positivity,?_⟩
  intro t ht
  have hid : A (y t-packRow c 0 0 0)=physicalLateColumn W j t-packRow c 0 0 0 := by
    rw [map_sub]
    change inverseLateCoordinates r m (lateCoordinates r m (physicalLateColumn W j t))-
      inverseLateCoordinates r m (packRow c 0 0 0)=_
    rw [inverseLateCoordinates_inverse]
    simp [inverseLateCoordinates,packRow]
  rw [← hid]
  calc
    _ ≤ ‖A‖*‖y t-packRow c 0 0 0‖ := A.le_opNorm _
    _ ≤ ‖A‖*(C*Real.exp (-g*t)) := mul_le_mul_of_nonneg_left (hb t ht) (norm_nonneg _)
    _ ≤ _ := by nlinarith [Real.exp_pos (-g*t),norm_nonneg A]

theorem physical_late_row_sharp_rate (r m g : ℝ) (hr : r ≠ 0)
    (hg0 : 0<g) (hg : g<decayGap r m) (W : ℝ → Mat4)
    (hW : NormalizedPhysicalFlow r m W) (L : Row4)
    (hL : Tendsto (fun x => lateScaling x*W x) (𝓝[>] (0 : ℝ)) (𝓝 (matrixFromRow L))) :
    ∃ C : ℝ,0<C ∧ ∀ ell : ℝ,0<ell → ell≤1 →
      ‖ell • observeRow (W ell)-L‖≤C*ell^g := by
  have ht : Tendsto (fun s : ℝ => Real.exp (-s)) atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [Function.comp_def] using Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    · exact Eventually.of_forall (fun s => Real.exp_pos _)
  have hcol (j : Phase) : Tendsto (physicalLateColumn W j) atTop (𝓝 (packRow (L j) 0 0 0)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have h := ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hL i)) j).comp ht
    have hv : matrixFromRow L i j=packRow (L j) 0 0 0 i := by
      rcases i with ⟨a,b⟩
      fin_cases a <;> fin_cases b <;> simp [matrixFromRow,packRow,q]
    rw [hv] at h
    exact h
  choose C hC hbound using fun j => physical_late_column_sharp_rate r m g hr hg0 hg W hW j (L j) (hcol j)
  let K := ∑ j : Phase,C j
  have hK : 0<K := Finset.sum_pos (fun j _ => hC j) Finset.univ_nonempty
  refine ⟨K,hK,?_⟩
  intro ell hell hell1
  have hs : 0≤-Real.log ell := neg_nonneg.mpr (Real.log_nonpos hell.le hell1)
  have hex : Real.exp (-g*(-Real.log ell))=ell^g := by
    rw [Real.rpow_def_of_pos hell]
    congr 1
    ring
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hK.le (Real.rpow_nonneg hell.le g))).mpr
  intro j
  have he := (norm_le_pi_norm (physicalLateColumn W j (-Real.log ell)-packRow (L j) 0 0 0) q).trans
    (hbound j (-Real.log ell) hs)
  rw [hex] at he
  have hid : physicalLateColumn W j (-Real.log ell) q=ell*W ell q j := by
    dsimp [physicalLateColumn,physicalLateMatrix]
    rw [neg_neg,Real.exp_log hell]
    simp [lateScaling,Matrix.diagonal_mul,q]
  have hCj : C j≤K := Finset.single_le_sum (fun i _ => (hC i).le) (Finset.mem_univ j)
  change ‖ell*W ell q j-L j‖≤K*ell^g
  have he' : ‖ell*W ell q j-L j‖≤C j*ell^g := by
    simpa [Pi.sub_apply,hid,packRow,q] using! he
  exact he'.trans (mul_le_mul_of_nonneg_right hCj (Real.rpow_nonneg hell.le g))

end Inflation.Modulation

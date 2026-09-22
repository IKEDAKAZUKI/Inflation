import Mukanov.Symplectic.FundamentalEvolution
import Mukanov.Analysis.VolterraConstruction
import Mukanov.Symplectic.NormalizedFlow
import Mukanov.Analysis.ImproperIntegralHalfLine
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntegrableOn


namespace Mukanov
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator

lemma ac_constant {E : Type*} [PseudoMetricSpace E] (v : E) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun _ : ℝ => v) a b := by
  simp only [AbsolutelyContinuousOnInterval,dist_self,Finset.sum_const_zero]
  exact tendsto_const_nhds

lemma ac_finite_sum {E ι : Type*} [NormedAddCommGroup E] {a b : ℝ}
    (s : Finset ι) (f : ι → ℝ → E)
    (hf : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t => ∑ i ∈ s, f i t) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ac_constant (0:E) a b
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self _ _)).fun_add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

lemma ac_linear_map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {f : ℝ → E}
    (T : E →L[ℝ] F) (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => T (f t)) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro e he
  have hT : 0 < ‖T‖+1 := by positivity
  obtain ⟨d,hd,h⟩ := hf (e/(‖T‖+1)) (div_pos he hT)
  refine ⟨d,hd,?_⟩
  intro p hp hsmall
  have hh := h p hp hsmall
  calc
    _ ≤ ‖T‖*(∑ i ∈ Finset.range p.1,dist (f (p.2 i).1) (f (p.2 i).2)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [dist_eq_norm,← map_sub,dist_eq_norm]
      exact T.le_opNorm _
    _ ≤ (‖T‖+1)*(∑ i ∈ Finset.range p.1,dist (f (p.2 i).1) (f (p.2 i).2)) :=
      mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg (fun _ _ => dist_nonneg))
    _ < (‖T‖+1)*(e/(‖T‖+1)) := mul_lt_mul_of_pos_left hh hT
    _ = e := mul_div_cancel₀ e hT.ne'

lemma ac_congr_on {E : Type*} [PseudoMetricSpace E] {a b : ℝ} {f g : ℝ → E}
    (hf : AbsolutelyContinuousOnInterval f a b) (hfg : EqOn f g (uIcc a b)) :
    AbsolutelyContinuousOnInterval g a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro e he
  obtain ⟨d,hd,h⟩ := hf e he
  refine ⟨d,hd,?_⟩
  intro p hp hsmall
  have hv : (∑ i ∈ Finset.range p.1, dist (g (p.2 i).1) (g (p.2 i).2)) =
      ∑ i ∈ Finset.range p.1, dist (f (p.2 i).1) (f (p.2 i).2) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hfg (hp.1 i hi).1,hfg (hp.1 i hi).2]
  rw [hv]
  exact h p hp hsmall

def matrix4EntryCLM (i j : Phase) : Mat4 →L[ℝ] ℝ where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

lemma ac_matrix_entry {F : ℝ → Mat4} {a b : ℝ}
    (hF : AbsolutelyContinuousOnInterval F a b) (i j : Phase) :
    AbsolutelyContinuousOnInterval (fun t => F t i j) a b := ac_linear_map (matrix4EntryCLM i j) hF

/-- Entrywise absolute continuity is equivalent here to absolute continuity
in the genuine finite-dimensional matrix norm, not a replacement definition. -/
theorem ac_matrix_of_entries {F : ℝ → Mat4} {a b : ℝ}
    (hF : ∀ i j, AbsolutelyContinuousOnInterval (fun t => F t i j) a b) :
    AbsolutelyContinuousOnInterval F a b := by
  have h := ac_finite_sum Finset.univ (fun i t => ∑ j : Phase, F t i j • (Matrix.single i j (1:ℝ)))
    (fun i _ => ac_finite_sum Finset.univ (fun j t => F t i j • Matrix.single i j (1:ℝ))
      (fun j _ => (hF i j).fun_smul (ac_constant (Matrix.single i j (1:ℝ)) a b)))
  have he : (fun t => ∑ i : Phase, ∑ j : Phase, F t i j • Matrix.single i j (1:ℝ))=F := by
    funext t
    simp only [Matrix.smul_single,smul_eq_mul,mul_one]
    exact Matrix.sum_sum_single (F t)
  rwa [he] at h

lemma ac_matrix_transpose {F : ℝ → Mat4} {a b : ℝ}
    (hF : AbsolutelyContinuousOnInterval F a b) :
    AbsolutelyContinuousOnInterval (fun t => (F t).transpose) a b :=
  ac_matrix_of_entries (fun i j => ac_matrix_entry hF j i)

lemma ac_matrix_mul {F G : ℝ → Mat4} {a b : ℝ}
    (hF : AbsolutelyContinuousOnInterval F a b) (hG : AbsolutelyContinuousOnInterval G a b) :
    AbsolutelyContinuousOnInterval (fun t => F t*G t) a b := by
  apply ac_matrix_of_entries
  intro i j
  exact ac_finite_sum Finset.univ (fun k t => F t i k*G t k j)
    (fun k _ => (ac_matrix_entry hF i k).fun_mul (ac_matrix_entry hG k j))

/-- Usual local absolute continuity on the open half-line, retaining values
at every point and the original matrix norm. -/
def LocallyACMatrixOnIoi (F : ℝ → Mat4) (a : ℝ) : Prop :=
  ∀ b c : ℝ, a<b → a<c → AbsolutelyContinuousOnInterval F b c

lemma locallyACMatrix_continuousOn {F : ℝ → Mat4} {a : ℝ}
    (hF : LocallyACMatrixOnIoi F a) : ContinuousOn F (Ioi a) := by
  intro x hx
  change a<x at hx
  have hb : a<(a+x)/2 := by linarith
  have hc : a<x+1 := by linarith
  have hlocal := (hF ((a+x)/2) (x+1) hb hc).continuousOn
  apply (hlocal.continuousAt _).continuousWithinAt
  rw [uIcc_of_le (by linarith : (a+x)/2 ≤ x+1)]
  exact Icc_mem_nhds (by linarith) (by linarith)

/-- An actual Bochner-integrable tail is locally absolutely continuous. -/
theorem integrable_matrix_tail_ac {f : ℝ → Mat4} (hf : Integrable f) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun x => ∫ u in Ioi x, f u) a b := by
  apply ac_matrix_of_entries
  intro i j
  have hi := (matrix4EntryCLM i j).integrable_comp hf
  have he : (fun x => (∫ u in Ioi x,f u) i j) = realTail (fun u => f u i j) := by
    funext x
    exact ((matrix4EntryCLM i j).integral_comp_comm hf.integrableOn).symm
  rw [he]
  exact realTail_absolutelyContinuous hi a b

/-- Almost-everywhere differentiation of the actual matrix tail, with no
continuity assumption on the integrable coefficient. -/
theorem integrable_matrix_tail_ae_derivative {f : ℝ → Mat4} (hf : Integrable f) :
    ∀ᵐ x, HasDerivAt (fun y => ∫ u in Ioi y,f u) (-f x) x := by
  have he : (fun y => ∫ u in Ioi y,f u)=
      (fun y => (∫ u in Ioi (0:ℝ),f u)-∫ u in (0:ℝ)..y,f u) := by
    funext y
    have h := intervalIntegral.integral_interval_add_Ioi
      (hf.integrableOn (s := Ioi (0:ℝ))) (hf.integrableOn (s := Ioi y))
    exact eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using h)
  rw [he]
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hf.locallyIntegrable] with x hx
  convert! (hasDerivAt_const x (∫ u in Ioi (0:ℝ),f u)).sub (hx 0) using 1 <;> simp

/-- The existing Volterra series solves the ODE a.e. for every L1 matrix
coefficient. This does not add an ODE property to the definition of the series. -/
theorem volterraSeries_ac_and_ae (L : ℝ → Mat4) (hL : Integrable L) :
    (∀ a b, AbsolutelyContinuousOnInterval (fun x => volterraSeries L hL x) a b) ∧
    (∀ᵐ x, HasDerivAt (fun y => volterraSeries L hL y) (L x*volterraSeries L hL x) x) := by
  have hp := volterra_product_integrable hL (volterraSeries L hL)
  have he : (fun x => volterraSeries L hL x)=
      (fun x => (1:Mat4)-∫ u in Ioi x,L u*volterraSeries L hL u) :=
    funext (volterraSeries_equation L hL)
  rw [he]
  constructor
  · intro a b
    exact (ac_constant (1:Mat4) a b).fun_sub (integrable_matrix_tail_ac hp a b)
  · filter_upwards [integrable_matrix_tail_ae_derivative hp] with x hx
    convert! (hasDerivAt_const x (1:Mat4)).sub hx using 1 <;> simp [← he]

/-- The original normalized half-line construction requires only L1, not
continuous coefficients, for both local AC and the a.e. ODE. -/
theorem normalizedHalfLine_ac_and_ae {a : ℝ} {L : ℝ → Mat4}
    (hL : IntegrableOn L (Ioi a)) :
    LocallyACMatrixOnIoi (fun x => normalizedHalfLineSolution a L hL x) a ∧
    (∀ᵐ x, a<x → HasDerivAt (fun y => normalizedHalfLineSolution a L hL y)
      (L x*normalizedHalfLineSolution a L hL x) x) := by
  have h := volterraSeries_ac_and_ae (volterraCutoff a L) (volterraCutoff_integrable hL)
  constructor
  · intro b c _ _
    exact h.1 b c
  · filter_upwards [h.2] with x hx
    intro hxa
    simpa [normalizedHalfLineSolution,volterraCutoff,hxa] using hx

end Mukanov


namespace Mukanov
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator

/-- The symplectic pairing of two actual locally AC solutions is constant.
Differentiation and the Hamiltonian identity are required only almost everywhere. -/
theorem ac_pair_form_endpoints {F G K : ℝ → Mat4} {a b : ℝ}
    (hF : AbsolutelyContinuousOnInterval F a b)
    (hG : AbsolutelyContinuousOnInterval G a b)
    (hdF : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt F (K t*F t) t)
    (hdG : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt G (K t*G t) t)
    (hK : ∀ᵐ t, t ∈ uIcc a b → (K t).transpose*omega4+omega4*K t=0) :
    (F a).transpose*omega4*G a=(F b).transpose*omega4*G b := by
  let J := fun t => (F t).transpose*omega4*G t
  have hJ : AbsolutelyContinuousOnInterval J a b :=
    ac_matrix_mul (ac_matrix_mul (ac_matrix_transpose hF) (ac_constant omega4 a b)) hG
  have hdJ : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt J 0 t := by
    filter_upwards [hdF,hdG,hK] with t hf hg hk
    intro ht
    have hfT : HasDerivAt (fun s => (F s).transpose) (K t*F t).transpose t := by
      simpa only [Function.comp_def,transpose4CLM_apply] using
        transpose4CLM.hasFDerivAt.comp_hasDerivAt t (hf ht)
    have h := (hfT.mul_const omega4).mul (hg ht)
    have he : (K t*F t).transpose*omega4*G t+(F t).transpose*omega4*(K t*G t)=0 := by
      rw [Matrix.transpose_mul]
      calc
        _ = (F t).transpose*((K t).transpose*omega4+omega4*K t)*G t := by noncomm_ring
        _ = 0 := by rw [hk ht]; simp
    rw [he] at h
    exact h
  obtain ⟨C,hC⟩ := hJ.const_of_ae_hasDerivAt_zero hdJ
  exact (hC a left_mem_uIcc).trans (hC b right_mem_uIcc).symm

lemma positive_of_mem_uIcc {a x y t : ℝ} (hx : a<x) (hy : a<y) (ht : t ∈ uIcc x y) : a<t :=
  (lt_min hx hy).trans_le ht.1

/-- The normalization at infinity determines the conserved pairing. No
classical derivative or coefficient continuity is smuggled into the hypotheses. -/
theorem ac_normalized_pair_form {F G K : ℝ → Mat4} {a : ℝ}
    (hF : LocallyACMatrixOnIoi F a) (hG : LocallyACMatrixOnIoi G a)
    (hdF : ∀ᵐ t, a<t → HasDerivAt F (K t*F t) t)
    (hdG : ∀ᵐ t, a<t → HasDerivAt G (K t*G t) t)
    (hK : ∀ᵐ t, a<t → (K t).transpose*omega4+omega4*K t=0)
    (hf : Tendsto F atTop (𝓝 (1:Mat4))) (hg : Tendsto G atTop (𝓝 (1:Mat4))) :
    ∀ x>a,(F x).transpose*omega4*G x=omega4 := by
  let J := fun t => (F t).transpose*omega4*G t
  have hJ : Tendsto J atTop (𝓝 omega4) := by
    have ht : Tendsto (fun t => (F t).transpose) atTop (𝓝 (1:Mat4)) := by
      simpa only [Function.comp_def,transpose4CLM_apply,Matrix.transpose_one] using
        (transpose4CLM.continuous.tendsto (1:Mat4)).comp hf
    simpa [J] using (ht.mul tendsto_const_nhds).mul hg
  intro x hx
  have hconst : ∀ y>a,J x=J y := by
    intro y hy
    exact ac_pair_form_endpoints (hF x y hx hy) (hG x y hx hy)
      (hdF.mono (fun t h ht => h (positive_of_mem_uIcc hx hy ht)))
      (hdG.mono (fun t h ht => h (positive_of_mem_uIcc hx hy ht)))
      (hK.mono (fun t h ht => h (positive_of_mem_uIcc hx hy ht)))
  have hlim : Tendsto J atTop (𝓝 (J x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop a] with y hy
    exact hconst y hy
  exact tendsto_nhds_unique hlim hJ

/-- Actual normalized, locally AC Hamiltonian solutions are symplectic at
EVERY point of the open half-line, although their ODE holds only a.e. -/
theorem ac_normalized_symplectic {F K : ℝ → Mat4} {a : ℝ}
    (hF : LocallyACMatrixOnIoi F a)
    (hdF : ∀ᵐ t, a<t → HasDerivAt F (K t*F t) t)
    (hK : ∀ᵐ t, a<t → (K t).transpose*omega4+omega4*K t=0)
    (hf : Tendsto F atTop (𝓝 (1:Mat4))) :
    ∀ x>a,IsPaperSymplectic (F x) := by
  intro x hx
  exact paperSymplectic_of_transpose_form (ac_normalized_pair_form hF hF hdF hdF hK hf hf x hx)

lemma symplectic_pair_cancel {F G : Mat4} (hs : F.transpose*omega4*F=omega4)
    (hc : F.transpose*omega4*G=omega4) : F=G := by
  let A := -omega4*F.transpose*omega4
  have hAF : A*F=1 := by
    dsimp [A]
    calc
      _ = -omega4*(F.transpose*omega4*F) := by noncomm_ring
      _ = 1 := by rw [hs,neg_mul,omega4_mul_self,neg_neg]
  have hAG : A*G=1 := by
    dsimp [A]
    calc
      _ = -omega4*(F.transpose*omega4*G) := by noncomm_ring
      _ = 1 := by rw [hc,neg_mul,omega4_mul_self,neg_neg]
  have hFA := mul_eq_one_comm.mp hAF
  calc
    F = F*(A*G) := by rw [hAG,mul_one]
    _ = G := by rw [← mul_assoc,hFA,one_mul]

/-- Uniqueness of the normalized Hamiltonian solution at merely L1/AC
regularity, not a uniqueness assertion restricted to classical solutions. -/
theorem ac_normalized_solution_unique {F G K : ℝ → Mat4} {a : ℝ}
    (hF : LocallyACMatrixOnIoi F a) (hG : LocallyACMatrixOnIoi G a)
    (hdF : ∀ᵐ t, a<t → HasDerivAt F (K t*F t) t)
    (hdG : ∀ᵐ t, a<t → HasDerivAt G (K t*G t) t)
    (hK : ∀ᵐ t, a<t → (K t).transpose*omega4+omega4*K t=0)
    (hf : Tendsto F atTop (𝓝 (1:Mat4))) (hg : Tendsto G atTop (𝓝 (1:Mat4))) :
    ∀ x>a,F x=G x := by
  intro x hx
  exact symplectic_pair_cancel (ac_normalized_pair_form hF hF hdF hdF hK hf hf x hx)
    (ac_normalized_pair_form hF hG hdF hdG hK hf hg x hx)

/-- The already constructed L1 Volterra series is itself symplectic if its
actual coefficient is Hamiltonian almost everywhere. -/
theorem volterraSeries_hamiltonian_symplectic (L : ℝ → Mat4) (hL : Integrable L)
    (hHam : ∀ᵐ t,(L t).transpose*omega4+omega4*L t=0) (x : ℝ) :
    IsPaperSymplectic (volterraSeries L hL x) := by
  have h := volterraSeries_ac_and_ae L hL
  exact ac_normalized_symplectic (a := x-1) (fun b c _ _ => h.1 b c)
    (h.2.mono (fun t ht _ => ht)) (hHam.mono (fun t ht _ => ht))
    (volterra_solution_tendsto_one hL _ (volterraSeries_equation L hL)) x (by linarith)

end Mukanov


namespace Mukanov
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator

lemma matrixIntervalPrimitive_ac {f : ℝ → Mat4} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    AbsolutelyContinuousOnInterval (fun x => ∫ u in a..x,f u) a b := by
  apply ac_matrix_of_entries
  intro i j
  have hi : IntervalIntegrable (fun u => f u i j) volume a b :=
    ⟨(matrix4EntryCLM i j).integrable_comp hf.1,(matrix4EntryCLM i j).integrable_comp hf.2⟩
  apply ac_congr_on (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  intro x hx
  have hax : IntervalIntegrable f volume a x := by
    apply hf.mono_set'
    grind [uIoc,uIcc]
  exact (matrix4EntryCLM i j).intervalIntegral_comp_comm hax

/-- Local AC of the canonical CONDITIONAL tail primitive. Infinite absolute
integrability is not imposed on the oscillatory kernel. -/
theorem improperMatrixPrimitive_locallyAC {f : ℝ → Mat4} {a : ℝ}
    (hf : LocallyIntervalIntegrableOnIci f a)
    (hAll : ∀ x≥a,ImproperIntegrableAtTop f x) :
    LocallyACMatrixOnIoi (improperIntegralAtTop f) a := by
  intro b c hb hc
  have hp := matrixIntervalPrimitive_ac (hf b hb.le c hc.le)
  apply ac_congr_on ((ac_constant (improperIntegralAtTop f b) b c).fun_sub hp)
  intro x hx
  have hxa := (positive_of_mem_uIcc hb hc hx).le
  have h := improperIntegralAtTop_sub_on_Ici hf hb.le hxa (hAll b hb.le) (hAll x hxa)
  calc
    improperIntegralAtTop f b-∫ u in b..x,f u =
      improperIntegralAtTop f b+(improperIntegralAtTop f x-improperIntegralAtTop f b) := by rw [h]; abel
    _ = improperIntegralAtTop f x := by abel

/-- Almost-everywhere derivative of the same improper primitive, obtained
on a countable finite-interval cover rather than from continuity of f. -/
theorem improperMatrixPrimitive_ae_derivative {f : ℝ → Mat4} {a : ℝ}
    (hf : LocallyIntervalIntegrableOnIci f a)
    (hAll : ∀ x≥a,ImproperIntegrableAtTop f x) :
    ∀ᵐ x, a<x → HasDerivAt (improperIntegralAtTop f) (-f x) x := by
  have hn (n : ℕ) : ∀ᵐ x, x ∈ uIcc a (a+n+1) →
      HasDerivAt (fun y => ∫ u in a..y,f u) (f x) x := by
    have hi := (hf a le_rfl (a+n+1) (by have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith)).ae_hasDerivAt_integral
    filter_upwards [hi] with x hx
    intro hm
    exact hx hm a left_mem_uIcc
  have hall : ∀ᵐ x, ∀ n : ℕ, x ∈ uIcc a (a+n+1) →
      HasDerivAt (fun y => ∫ u in a..y,f u) (f x) x := ae_all_iff.mpr hn
  filter_upwards [hall] with x hx
  intro hxa
  obtain ⟨n,hn⟩ := exists_nat_gt (x-a)
  have hmem : x ∈ uIcc a (a+n+1) := by
    rw [uIcc_of_le (by have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith : a ≤ a+n+1)]
    constructor <;> linarith
  have hd := (hasDerivAt_const x (improperIntegralAtTop f a)).sub (hx n hmem)
  apply (show HasDerivAt (fun y => improperIntegralAtTop f a-∫ u in a..y,f u) (-f x) x by
    convert! hd using 1 <;> simp only [zero_sub]).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hxa] with y hy
  have h := improperIntegralAtTop_sub_on_Ici hf le_rfl hy.le (hAll a le_rfl) (hAll y hy.le)
  calc
    improperIntegralAtTop f y = (improperIntegralAtTop f y-improperIntegralAtTop f a)+
      improperIntegralAtTop f a := by abel
    _ = _ := by rw [h]; abel

end Mukanov


namespace Mukanov
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator

/-- Uniqueness on an actual finite interval for AC Hamiltonian solutions. -/
theorem ac_hamiltonian_initial_unique {F G K : ℝ → Mat4} {a b : ℝ}
    (hF : AbsolutelyContinuousOnInterval F a b)
    (hG : AbsolutelyContinuousOnInterval G a b)
    (hdF : ∀ᵐ t,t ∈ uIcc a b → HasDerivAt F (K t*F t) t)
    (hdG : ∀ᵐ t,t ∈ uIcc a b → HasDerivAt G (K t*G t) t)
    (hK : ∀ᵐ t,t ∈ uIcc a b → (K t).transpose*omega4+omega4*K t=0)
    (hs : IsPaperSymplectic (F b)) (hinit : F a=G a) : F b=G b := by
  have hself := ac_pair_form_endpoints hF hF hdF hdF hK
  have hcross := ac_pair_form_endpoints hF hG hdF hdG hK
  have hsf := paperSymplectic_transpose_form hs
  have hcf : (F b).transpose*omega4*G b=omega4 := by
    rw [← hcross,← hinit,hself,hsf]
  exact symplectic_pair_cancel hsf hcf

noncomputable def acPatchLower (n : ℕ) : ℝ := 1/((n:ℝ)+2)
noncomputable def acPatchUpper (a : ℝ) (n : ℕ) : ℝ := a+n+2
noncomputable def acPatchDomain (a : ℝ) (n : ℕ) : Set ℝ := Ioo (acPatchLower n) (acPatchUpper a n)

lemma acPatchLower_pos (n : ℕ) : 0<acPatchLower n := by unfold acPatchLower; positivity
lemma acPatchLower_le_half (n : ℕ) : acPatchLower n ≤ (1/2:ℝ) := by
  unfold acPatchLower
  apply one_div_le_one_div_of_le (by norm_num)
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma acPatch_anchor_mem {a : ℝ} (ha : 0<a) (n : ℕ) : a+1 ∈ acPatchDomain a n := by
  constructor
  · exact (acPatchLower_le_half n).trans_lt (by linarith)
  · unfold acPatchUpper
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith

lemma acPatch_mem_pos {a x : ℝ} {n : ℕ} (hx : x ∈ acPatchDomain a n) : 0<x :=
  (acPatchLower_pos n).trans hx.1

lemma acPatch_monotone (a : ℝ) : Monotone (acPatchDomain a) := by
  intro n m hnm x hx
  have hnmr : (n:ℝ) ≤ m := Nat.cast_le.mpr hnm
  constructor
  · exact (one_div_le_one_div_of_le (by positivity : (0:ℝ)<n+2)
      (by linarith : (n:ℝ)+2 ≤ m+2)).trans_lt hx.1
  · change x<a+m+2
    have hh : x<a+n+2 := hx.2
    linarith

lemma acPatch_cover {a x : ℝ} (hx : 0<x) : ∃ n : ℕ,x ∈ acPatchDomain a n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (1/x) (x-a))
  have h1 : 1/x<(n:ℝ) := (le_max_left _ _).trans_lt hn
  have h2 : x-a<(n:ℝ) := (le_max_right _ _).trans_lt hn
  refine ⟨n,?_,?_⟩
  · change 1/((n:ℝ)+2)<x
    apply (div_lt_iff₀ (by positivity : (0:ℝ)<n+2)).mpr
    have ht := (div_lt_iff₀ hx).mp h1
    nlinarith
  · change x<a+n+2
    linarith

lemma acPatch_interval {a b c : ℝ} (hb : 0<b) (hc : 0<c) :
    ∃ n : ℕ,uIcc b c ⊆ acPatchDomain a n := by
  obtain ⟨n,hn⟩ := acPatch_cover (a := a) hb
  obtain ⟨m,hm⟩ := acPatch_cover (a := a) hc
  have hbn := acPatch_monotone a (le_max_left n m) hn
  have hcn := acPatch_monotone a (le_max_right n m) hm
  refine ⟨max n m,?_⟩
  intro t ht
  exact ⟨(lt_min hbn.1 hcn.1).trans_le ht.1,ht.2.trans_lt (max_lt hbn.2 hcn.2)⟩

/-- A real L1 coefficient cut off on a finite interval. Its discontinuous
endpoints are legal: neither continuity nor differentiability of K is used. -/
noncomputable def acPatchCoefficient (K : ℝ → Mat4) (a : ℝ) (n : ℕ) : ℝ → Mat4 :=
  (Icc (acPatchLower n) (acPatchUpper a n)).indicator K

lemma acPatchCoefficient_integrable {K : ℝ → Mat4} {a : ℝ} (ha : 0<a)
    (hK : ∀ b>0,∀ c>0,IntervalIntegrable K volume b c) (n : ℕ) :
    Integrable (acPatchCoefficient K a n) := by
  have hanchor := acPatch_anchor_mem ha n
  have hi := hK _ (acPatchLower_pos n) _ ((acPatchLower_pos n).trans (hanchor.1.trans hanchor.2))
  apply (integrable_indicator_iff measurableSet_Icc).mpr
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (hanchor.1.trans hanchor.2).le).mp hi

lemma acPatchCoefficient_hamiltonian {K : ℝ → Mat4} (a : ℝ)
    (hK : ∀ᵐ t,0<t → (K t).transpose*omega4+omega4*K t=0) (n : ℕ) :
    ∀ᵐ t,(acPatchCoefficient K a n t).transpose*omega4+omega4*acPatchCoefficient K a n t=0 := by
  filter_upwards [hK] with t ht
  by_cases hm : t ∈ Icc (acPatchLower n) (acPatchUpper a n)
  · simpa only [acPatchCoefficient,indicator_of_mem hm] using ht ((acPatchLower_pos n).trans_le hm.1)
  · simp [acPatchCoefficient,hm]

/-- One locally AC Hamiltonian fundamental matrix on the entire positive
half-line, agreeing with the SAME given ultraviolet tail. A countable cover
keeps all almost-everywhere exceptional sets measurable and null. -/
theorem hamiltonian_L1_global_fundamental {F K : ℝ → Mat4} {a : ℝ}
    (ha : 0<a) (hKloc : ∀ b>0,∀ c>0,IntervalIntegrable K volume b c)
    (hK : ∀ᵐ t,0<t → (K t).transpose*omega4+omega4*K t=0)
    (hFAC : LocallyACMatrixOnIoi F a)
    (hF : ∀ᵐ t,a<t → HasDerivAt F (K t*F t) t)
    (hsF : ∀ t>a,IsPaperSymplectic (F t)) :
    ∃ W : ℝ → Mat4,LocallyACMatrixOnIoi W 0 ∧
      (∀ᵐ t,0<t → HasDerivAt W (K t*W t) t) ∧
      (∀ t>0,IsPaperSymplectic (W t)) ∧ (∀ t>a,W t=F t) := by
  classical
  let b := a+1
  have hb : a<b := by dsimp [b]; linarith
  let L := acPatchCoefficient K a
  let hLi := fun n => acPatchCoefficient_integrable ha hKloc n
  let Z := fun n => volterraSeries (L n) (hLi n)
  let U := fun n t => Z n t*(Z n b)⁻¹*F b
  have hZ (n : ℕ) (t : ℝ) : IsPaperSymplectic (Z n t) :=
    volterraSeries_hamiltonian_symplectic _ (hLi n) (acPatchCoefficient_hamiltonian a hK n) t
  have hZinv (n : ℕ) : IsPaperSymplectic ((Z n b)⁻¹) := by
    change (Z n b)⁻¹*omega4*((Z n b)⁻¹).transpose=omega4
    calc
      _ = (Z n b)⁻¹*(Z n b*omega4*(Z n b).transpose)*((Z n b)⁻¹).transpose := by rw [hZ n b]
      _ = ((Z n b)⁻¹*Z n b)*omega4*((Z n b)⁻¹*Z n b).transpose := by
        rw [Matrix.transpose_mul]; noncomm_ring
      _ = omega4 := by rw [paperSymplectic_inv_mul (hZ n b)]; simp
  have hU (n : ℕ) (t : ℝ) : IsPaperSymplectic (U n t) :=
    paperSymplectic_mul (paperSymplectic_mul (hZ n t) (hZinv n)) (hsF b hb)
  have hUb (n : ℕ) : U n b=F b := by
    dsimp [U]
    rw [paperSymplectic_mul_inv (hZ n b),one_mul]
  have hUAC (n : ℕ) (x y : ℝ) : AbsolutelyContinuousOnInterval (U n) x y :=
    ac_matrix_mul (ac_matrix_mul ((volterraSeries_ac_and_ae (L n) (hLi n)).1 x y)
      (ac_constant ((Z n b)⁻¹) x y)) (ac_constant (F b) x y)
  have hUd (n : ℕ) : ∀ᵐ t,t ∈ acPatchDomain a n → HasDerivAt (U n) (K t*U n t) t := by
    filter_upwards [(volterraSeries_ac_and_ae (L n) (hLi n)).2] with t ht
    intro htn
    have hm : t ∈ Icc (acPatchLower n) (acPatchUpper a n) := ⟨htn.1.le,htn.2.le⟩
    have hd := (ht.mul_const ((Z n b)⁻¹)).mul_const (F b)
    simpa only [U,Z,L,acPatchCoefficient,indicator_of_mem hm,mul_assoc] using hd
  have hseg (n : ℕ) {t : ℝ} (ht : t ∈ acPatchDomain a n) : uIcc b t ⊆ acPatchDomain a n := by
    intro u hu
    have hbn := acPatch_anchor_mem ha n
    exact ⟨(lt_min hbn.1 ht.1).trans_le hu.1,hu.2.trans_lt (max_lt hbn.2 ht.2)⟩
  have hagree (n m : ℕ) {t : ℝ} (htn : t ∈ acPatchDomain a n) (htm : t ∈ acPatchDomain a m) :
      U n t=U m t := by
    apply ac_hamiltonian_initial_unique (hUAC n b t) (hUAC m b t)
      ((hUd n).mono (fun u hu hm => hu (hseg n htn hm)))
      ((hUd m).mono (fun u hu hm => hu (hseg m htm hm)))
      (hK.mono (fun u hu hm => hu (acPatch_mem_pos (hseg n htn hm)))) (hU n t)
    rw [hUb,hUb]
  have htail (n : ℕ) {t : ℝ} (htn : t ∈ acPatchDomain a n) (hta : a<t) : U n t=F t := by
    exact ac_hamiltonian_initial_unique (hUAC n b t) (hFAC b t hb hta)
      ((hUd n).mono (fun u hu hm => hu (hseg n htn hm)))
      (hF.mono (fun u hu hm => hu (positive_of_mem_uIcc hb hta hm)))
      (hK.mono (fun u hu hm => hu (acPatch_mem_pos (hseg n htn hm)))) (hU n t) (hUb n)
  let index := fun x (hx : 0<x) => Classical.choose (acPatch_cover (a := a) hx)
  have hindex (x : ℝ) (hx : 0<x) : x ∈ acPatchDomain a (index x hx) :=
    Classical.choose_spec (acPatch_cover (a := a) hx)
  let W := fun x => if hx : 0<x then U (index x hx) x else (1:Mat4)
  have hWU (n : ℕ) {t : ℝ} (htn : t ∈ acPatchDomain a n) : W t=U n t := by
    have ht0 := acPatch_mem_pos htn
    rw [show W t=U (index t ht0) t from dif_pos ht0]
    exact hagree (index t ht0) n (hindex t ht0) htn
  refine ⟨W,?_,?_,?_,?_⟩
  · intro x y hx hy
    obtain ⟨n,hn⟩ := acPatch_interval (a := a) hx hy
    exact ac_congr_on (hUAC n x y) (fun t ht => (hWU n (hn ht)).symm)
  · have hall : ∀ᵐ t,∀ n : ℕ,t ∈ acPatchDomain a n → HasDerivAt (U n) (K t*U n t) t :=
      ae_all_iff.mpr hUd
    filter_upwards [hall] with t ht
    intro ht0
    let n := index t ht0
    have htn := hindex t ht0
    rw [hWU n htn]
    apply (ht n htn).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds htn.1 htn.2] with u hu
    exact hWU n hu
  · intro t ht0
    rw [hWU (index t ht0) (hindex t ht0)]
    exact hU _ t
  · intro t hta
    have ht0 := ha.trans hta
    rw [hWU (index t ht0) (hindex t ht0)]
    exact htail _ (hindex t ht0) hta

end Mukanov

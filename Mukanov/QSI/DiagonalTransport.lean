import Mukanov.QSI.WassersteinCoupling
import Mukanov.Basic.Indices

namespace Mukanov
open MeasureTheory ProbabilityTheory

/-- Simultaneous pushforward of both coordinates of an actual coupling. -/
noncomputable def pushProbabilityCoupling {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {μ ν : Measure E} (c : ProbabilityCoupling μ ν) (f : E → F) (hf : Measurable f) :
    ProbabilityCoupling (μ.map f) (ν.map f) where
  joint := c.joint.map (fun z => (f z.1,f z.2))
  probability := by
    letI : IsProbabilityMeasure c.joint := c.probability
    exact Measure.isProbabilityMeasure_map ((hf.comp measurable_fst).prodMk
      (hf.comp measurable_snd)).aemeasurable
  fst_map := by
    rw [Measure.map_map measurable_fst (show Measurable (fun z : E × E => (f z.1,f z.2)) from (hf.comp measurable_fst).prodMk (hf.comp measurable_snd))]
    change c.joint.map (f ∘ Prod.fst)=μ.map f
    rw [← Measure.map_map hf measurable_fst,c.fst_map]
  snd_map := by
    rw [Measure.map_map measurable_snd (show Measurable (fun z : E × E => (f z.1,f z.2)) from (hf.comp measurable_fst).prodMk (hf.comp measurable_snd))]
    change c.joint.map (f ∘ Prod.snd)=ν.map f
    rw [← Measure.map_map hf measurable_snd,c.snd_map]

/-- Duplication is a Euclidean, rather than a max-norm, embedding. -/
def diagonalObservation : ℝ →L[ℝ] EuclideanSpace ℝ Quad where
  toFun x := WithLp.toLp 2 ![x,x]
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' r x := by ext i; fin_cases i <;> rfl
  cont := by fun_prop

@[simp] lemma diagonalObservation_zero (x : ℝ) : diagonalObservation x 0=x := rfl
@[simp] lemma diagonalObservation_one (x : ℝ) : diagonalObservation x 1=x := rfl

lemma diagonalObservation_norm_sq (x y : ℝ) :
    ‖diagonalObservation x-diagonalObservation y‖^2 = 2*‖x-y‖^2 := by
  simp [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs]
  ring

theorem diagonalCoupling_cost {μ ν : Measure ℝ} (c : ProbabilityCoupling μ ν) :
    quadraticCouplingCost (pushProbabilityCoupling c diagonalObservation (by fun_prop)) =
      2*quadraticCouplingCost c := by
  unfold quadraticCouplingCost pushProbabilityCoupling
  rw [lintegral_map' (by fun_prop) (by fun_prop)]
  simp only [diagonalObservation_norm_sq,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  norm_num only [ENNReal.ofReal_ofNat]
  exact lintegral_const_mul' 2 _ (by norm_num)

/-- Pushed-forward laws are supported on the exact diagonal, even without
moment assumptions. No nonsingular covariance is needed. -/
lemma diagonal_restore_ae (μ : Measure ℝ) :
    ∀ᵐ x ∂μ.map diagonalObservation, diagonalObservation (x 0)=x := by
  apply (ae_map_iff (by fun_prop : AEMeasurable diagonalObservation μ)
    (isClosed_eq (by fun_prop) continuous_id).measurableSet).mpr
  exact Filter.Eventually.of_forall (fun x => by rw [diagonalObservation_zero]; rfl)

/-- Projection of an arbitrary coupling of duplicated laws gives a coupling
of the original scalar laws; there is no Gaussian restriction. -/
noncomputable def diagonalPullCoupling {μ ν : Measure ℝ}
    (c : ProbabilityCoupling (μ.map diagonalObservation) (ν.map diagonalObservation)) :
    ProbabilityCoupling μ ν where
  joint := c.joint.map (fun z => (z.1 0,z.2 0))
  probability := by
    letI : IsProbabilityMeasure c.joint := c.probability
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  fst_map := by
    rw [Measure.map_map measurable_fst (by fun_prop)]
    change c.joint.map ((fun x : EuclideanSpace ℝ Quad => x 0) ∘ Prod.fst)=μ
    rw [← Measure.map_map (by fun_prop) measurable_fst,c.fst_map,Measure.map_map (by fun_prop) (by fun_prop)]
    change μ.map id=μ
    simp
  snd_map := by
    rw [Measure.map_map measurable_snd (by fun_prop)]
    change c.joint.map ((fun x : EuclideanSpace ℝ Quad => x 0) ∘ Prod.snd)=ν
    rw [← Measure.map_map (by fun_prop) measurable_snd,c.snd_map,Measure.map_map (by fun_prop) (by fun_prop)]
    change ν.map id=ν
    simp

theorem diagonalPullCoupling_cost {μ ν : Measure ℝ}
    (c : ProbabilityCoupling (μ.map diagonalObservation) (ν.map diagonalObservation)) :
    2*quadraticCouplingCost (diagonalPullCoupling c)=quadraticCouplingCost c := by
  have hx : ∀ᵐ z ∂c.joint, diagonalObservation (z.1 0)=z.1 := by
    apply ae_of_ae_map (μ := c.joint) (f := Prod.fst)
      (p := fun x : EuclideanSpace ℝ Quad => diagonalObservation (x 0)=x) measurable_fst.aemeasurable
    rw [c.fst_map]
    exact diagonal_restore_ae μ
  have hy : ∀ᵐ z ∂c.joint, diagonalObservation (z.2 0)=z.2 := by
    apply ae_of_ae_map (μ := c.joint) (f := Prod.snd)
      (p := fun x : EuclideanSpace ℝ Quad => diagonalObservation (x 0)=x) measurable_snd.aemeasurable
    rw [c.snd_map]
    exact diagonal_restore_ae ν
  unfold quadraticCouplingCost diagonalPullCoupling
  rw [lintegral_map' (by fun_prop) (by fun_prop),← lintegral_const_mul' 2 _ (by norm_num)]
  apply lintegral_congr_ae
  filter_upwards [hx,hy] with z hx hy
  have h := diagonalObservation_norm_sq (z.1 0) (z.2 0)
  rw [hx,hy] at h
  rw [h,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

/-- Coincident observations double genuine squared W2. This holds for all
scalar laws, with infinite costs retained in ENNReal. -/
theorem wasserstein2Sq_diagonal (μ ν : Measure ℝ) :
    wasserstein2Sq (μ.map diagonalObservation) (ν.map diagonalObservation) =
      2*wasserstein2Sq μ ν := by
  apply le_antisymm
  · change _ ≤ 2*(⨅ c : ProbabilityCoupling μ ν,quadraticCouplingCost c)
    rw [ENNReal.mul_iInf_of_ne (by norm_num : (2:ENNReal) ≠ 0) (by norm_num : (2:ENNReal) ≠ ⊤)]
    apply le_iInf
    intro c
    rw [← diagonalCoupling_cost c]
    exact wasserstein2Sq_le_cost _
  · apply le_iInf
    intro c
    calc
      2*wasserstein2Sq μ ν ≤ 2*quadraticCouplingCost (diagonalPullCoupling c) :=
        mul_le_mul' le_rfl (wasserstein2Sq_le_cost (diagonalPullCoupling c))
      _ = quadraticCouplingCost c := diagonalPullCoupling_cost c

end Mukanov

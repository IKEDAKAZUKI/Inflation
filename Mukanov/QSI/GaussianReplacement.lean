import Mukanov.QSI.GaussianMoments

namespace Mukanov
open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Joint observations of an arbitrary coupling, preserving all cross moments. -/
def couplingObservation : (ι ⊕ ι) →
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) → ℝ :=
  fun k z => Sum.elim (fun i => z.1 i) (fun j => z.2 j) k

lemma couplingObservation_measurable (k : ι ⊕ ι) : Measurable (couplingObservation k) := by
  rcases k with i | i
  · change Measurable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => z.1 i)
    fun_prop
  · change Measurable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => z.2 i)
    fun_prop

def gaussianPairSelect : EuclideanSpace ℝ (ι ⊕ ι) →L[ℝ]
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  (gaussianSelectCLM Sum.inl).prod (gaussianSelectCLM Sum.inr)

lemma gaussianCoupling_observation_memLp {m n : EuclideanSpace ℝ ι} {C D : Matrix ι ι ℝ}
    (c : ProbabilityCoupling (multivariateGaussian m C) (multivariateGaussian n D))
    (k : ι ⊕ ι) : MemLp (couplingObservation k) 2 c.joint := by
  rcases k with i | i
  · have h := gaussian_coordinate_memLp m C i
    rw [← c.fst_map] at h
    exact h.comp_of_map measurable_fst.aemeasurable
  · have h := gaussian_coordinate_memLp n D i
    rw [← c.snd_map] at h
    exact h.comp_of_map measurable_snd.aemeasurable

lemma gaussianCoupling_mean_left {m n : EuclideanSpace ℝ ι} {C D : Matrix ι ι ℝ}
    (c : ProbabilityCoupling (multivariateGaussian m C) (multivariateGaussian n D)) :
    gaussianSelectCLM Sum.inl (observationMean c.joint couplingObservation) = m := by
  ext i
  have h := integral_map (μ := c.joint) (φ := Prod.fst) measurable_fst.aemeasurable
    (f := fun x : EuclideanSpace ℝ ι => x i) (by fun_prop)
  rw [c.fst_map,gaussian_coordinate_mean] at h
  exact h.symm

lemma gaussianCoupling_mean_right {m n : EuclideanSpace ℝ ι} {C D : Matrix ι ι ℝ}
    (c : ProbabilityCoupling (multivariateGaussian m C) (multivariateGaussian n D)) :
    gaussianSelectCLM Sum.inr (observationMean c.joint couplingObservation) = n := by
  ext i
  have h := integral_map (μ := c.joint) (φ := Prod.snd) measurable_snd.aemeasurable
    (f := fun x : EuclideanSpace ℝ ι => x i) (by fun_prop)
  rw [c.snd_map,gaussian_coordinate_mean] at h
  exact h.symm

/-- The first diagonal covariance block is the original prescribed matrix.
The PSD premise is indispensable for covariance realization. -/
lemma gaussianCoupling_covariance_left {m n : EuclideanSpace ℝ ι} {C D : Matrix ι ι ℝ}
    (hC : C.PosSemidef)
    (c : ProbabilityCoupling (multivariateGaussian m C) (multivariateGaussian n D)) :
    (observationCovariance c.joint couplingObservation).submatrix Sum.inl Sum.inl = C := by
  ext i j
  have h := covariance_map_fun (μ := c.joint) (Z := Prod.fst)
    (X := fun x : EuclideanSpace ℝ ι => x i) (Y := fun x => x j)
    (by fun_prop) (by fun_prop) measurable_fst.aemeasurable
  rw [c.fst_map,covariance_eval_multivariateGaussian hC] at h
  exact h.symm

lemma gaussianCoupling_covariance_right {m n : EuclideanSpace ℝ ι} {C D : Matrix ι ι ℝ}
    (hD : D.PosSemidef)
    (c : ProbabilityCoupling (multivariateGaussian m C) (multivariateGaussian n D)) :
    (observationCovariance c.joint couplingObservation).submatrix Sum.inr Sum.inr = D := by
  ext i j
  have h := covariance_map_fun (μ := c.joint) (Z := Prod.snd)
    (X := fun x : EuclideanSpace ℝ ι => x i) (Y := fun x => x j)
    (by fun_prop) (by fun_prop) measurable_snd.aemeasurable
  rw [c.snd_map,covariance_eval_multivariateGaussian hD] at h
  exact h.symm

/-- Gaussian replacement of any coupling of PSD Gaussian marginals. Its
covariance is computed from the original coupling, not freely assigned. -/
noncomputable def gaussianCouplingReplacement {m n : EuclideanSpace ℝ ι}
    {C D : Matrix ι ι ℝ} (hC : C.PosSemidef) (hD : D.PosSemidef)
    (c : ProbabilityCoupling (multivariateGaussian m C) (multivariateGaussian n D)) :
    ProbabilityCoupling (multivariateGaussian m C) (multivariateGaussian n D) where
  joint := (multivariateGaussian (observationMean c.joint couplingObservation)
    (observationCovariance c.joint couplingObservation)).map gaussianPairSelect
  probability := by infer_instance
  fst_map := by
    letI : IsProbabilityMeasure c.joint := c.probability
    rw [Measure.map_map measurable_fst (by fun_prop)]
    change (multivariateGaussian (observationMean c.joint couplingObservation)
      (observationCovariance c.joint couplingObservation)).map (gaussianSelectCLM Sum.inl) = _
    rw [multivariateGaussian_map_select _
      (observationCovariance_posSemidef c.joint couplingObservation
        (gaussianCoupling_observation_memLp c)),gaussianCoupling_mean_left c,
      gaussianCoupling_covariance_left hC c]
  snd_map := by
    letI : IsProbabilityMeasure c.joint := c.probability
    rw [Measure.map_map measurable_snd (by fun_prop)]
    change (multivariateGaussian (observationMean c.joint couplingObservation)
      (observationCovariance c.joint couplingObservation)).map (gaussianSelectCLM Sum.inr) = _
    rw [multivariateGaussian_map_select _
      (observationCovariance_posSemidef c.joint couplingObservation
        (gaussianCoupling_observation_memLp c)),gaussianCoupling_mean_right c,
      gaussianCoupling_covariance_right hD c]

instance gaussianCouplingReplacement_isGaussian {m n : EuclideanSpace ℝ ι}
    {C D : Matrix ι ι ℝ} (hC : C.PosSemidef) (hD : D.PosSemidef)
    (c : ProbabilityCoupling (multivariateGaussian m C) (multivariateGaussian n D)) :
    IsGaussian (gaussianCouplingReplacement hC hD c).joint := by
  change IsGaussian ((multivariateGaussian _ _).map gaussianPairSelect)
  infer_instance

/-- Actual covariance equality, including every cross-covariance entry. -/
theorem gaussianCouplingReplacement_covariance {m n : EuclideanSpace ℝ ι}
    {C D : Matrix ι ι ℝ} (hC : C.PosSemidef) (hD : D.PosSemidef)
    (c : ProbabilityCoupling (multivariateGaussian m C) (multivariateGaussian n D)) :
    observationCovariance (gaussianCouplingReplacement hC hD c).joint couplingObservation =
      observationCovariance c.joint couplingObservation := by
  letI : IsProbabilityMeasure c.joint := c.probability
  have hp := observationCovariance_posSemidef c.joint couplingObservation
    (gaussianCoupling_observation_memLp c)
  ext i j
  change cov[couplingObservation i,couplingObservation j;
    (multivariateGaussian (observationMean c.joint couplingObservation)
      (observationCovariance c.joint couplingObservation)).map gaussianPairSelect] = _
  rw [covariance_map_fun (couplingObservation_measurable i).aestronglyMeasurable
    (couplingObservation_measurable j).aestronglyMeasurable (by fun_prop)]
  have he (k : ι ⊕ ι) : (fun x => couplingObservation k (gaussianPairSelect x)) =
      (fun x : EuclideanSpace ℝ (ι ⊕ ι) => x k) := by
    funext x; cases k <;> rfl
  rw [he i,he j,covariance_eval_multivariateGaussian hp]

/-- Replacement preserves the complete genuine quadratic coupling cost,
not merely a mean lower bound. All singular PSD marginals are retained. -/
theorem gaussianCouplingReplacement_cost {m n : EuclideanSpace ℝ ι}
    {C D : Matrix ι ι ℝ} (hC : C.PosSemidef) (hD : D.PosSemidef)
    (c : ProbabilityCoupling (multivariateGaussian m C) (multivariateGaussian n D)) :
    quadraticCouplingCost (gaussianCouplingReplacement hC hD c) = quadraticCouplingCost c := by
  letI : IsProbabilityMeasure c.joint := c.probability
  have hp := observationCovariance_posSemidef c.joint couplingObservation
    (gaussianCoupling_observation_memLp c)
  let γ := multivariateGaussian (observationMean c.joint couplingObservation)
    (observationCovariance c.joint couplingObservation)
  have hγ : IsProbabilityMeasure γ := inferInstance
  have hX := (IsGaussian.memLp_two_id (μ := γ)).continuousLinearMap_comp
    (gaussianSelectCLM (Sum.inl : ι → ι ⊕ ι))
  have hY := (IsGaussian.memLp_two_id (μ := γ)).continuousLinearMap_comp
    (gaussianSelectCLM (Sum.inr : ι → ι ⊕ ι))
  have he := observation_selection_cost c.joint couplingObservation
    (gaussianCoupling_observation_memLp c) (Sum.inl : ι → ι ⊕ ι) Sum.inr
  have hg := gaussianSelect_cost (observationMean c.joint couplingObservation) hp
    (Sum.inl : ι → ι ⊕ ι) Sum.inr
  have hc : quadraticCouplingCost (gaussianCouplingReplacement hC hD c) =
      ENNReal.ofReal (∫ z, ‖gaussianSelectCLM Sum.inl z-gaussianSelectCLM Sum.inr z‖^2 ∂γ) := by
    unfold quadraticCouplingCost gaussianCouplingReplacement
    rw [lintegral_map' (by fun_prop) (by fun_prop)]
    exact (ofReal_integral_eq_lintegral_ofReal (hX.sub hY).norm.integrable_sq
      (Filter.Eventually.of_forall fun z => sq_nonneg _)).symm
  rw [hc,quadraticCouplingCost_eq_ofReal c IsGaussian.memLp_two_id IsGaussian.memLp_two_id]
  apply congrArg ENNReal.ofReal
  exact hg.trans he.symm

/-- Restricting the infimum to Gaussian couplings changes no value: this is
a theorem derived by replacement, not a Gaussian-optimality assumption. -/
theorem gaussian_couplings_suffice {m n : EuclideanSpace ℝ ι}
    {C D : Matrix ι ι ℝ} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    wasserstein2Sq (multivariateGaussian m C) (multivariateGaussian n D) =
      ⨅ c : {c : ProbabilityCoupling (multivariateGaussian m C) (multivariateGaussian n D) //
        IsGaussian c.joint}, quadraticCouplingCost c.val := by
  apply le_antisymm
  · exact le_iInf fun c => wasserstein2Sq_le_cost c.val
  · apply le_iInf
    intro c
    calc
      _ ≤ quadraticCouplingCost (gaussianCouplingReplacement hC hD c) :=
        iInf_le (fun gc : {gc : ProbabilityCoupling (multivariateGaussian m C)
          (multivariateGaussian n D) // IsGaussian gc.joint} => quadraticCouplingCost gc.val)
          ⟨gaussianCouplingReplacement hC hD c,inferInstance⟩
      _ = quadraticCouplingCost c := gaussianCouplingReplacement_cost hC hD c

end Mukanov

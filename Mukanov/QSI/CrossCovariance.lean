import Mukanov.QSI.GaussianReplacement

namespace Mukanov
open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

noncomputable def couplingCrossCovariance {m n : EuclideanSpace ℝ ι}
    {C D : Matrix ι ι ℝ}
    (c : ProbabilityCoupling (multivariateGaussian m C) (multivariateGaussian n D)) :
    Matrix ι ι ℝ :=
  (observationCovariance c.joint couplingObservation).submatrix Sum.inl Sum.inr

/-- Feasibility is positivity of the full covariance, not a free restriction
on a formal cross matrix. No marginal invertibility is required. -/
def GaussianBlockFeasible (C D K : Matrix ι ι ℝ) : Prop :=
  (Matrix.fromBlocks C K (Matrix.transpose K) D).PosSemidef

theorem gaussianCoupling_covariance_blocks {m n : EuclideanSpace ℝ ι}
    {C D : Matrix ι ι ℝ} (hC : C.PosSemidef) (hD : D.PosSemidef)
    (c : ProbabilityCoupling (multivariateGaussian m C) (multivariateGaussian n D)) :
    observationCovariance c.joint couplingObservation =
      Matrix.fromBlocks C (couplingCrossCovariance c) (Matrix.transpose (couplingCrossCovariance c)) D := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · exact congrArg (fun A : Matrix ι ι ℝ => A i j) (gaussianCoupling_covariance_left hC c)
  · rfl
  · exact covariance_comm _ _
  · exact congrArg (fun A : Matrix ι ι ℝ => A i j) (gaussianCoupling_covariance_right hD c)

/-- Every arbitrary coupling gives a feasible cross covariance. -/
theorem couplingCrossCovariance_feasible {m n : EuclideanSpace ℝ ι}
    {C D : Matrix ι ι ℝ} (hC : C.PosSemidef) (hD : D.PosSemidef)
    (c : ProbabilityCoupling (multivariateGaussian m C) (multivariateGaussian n D)) :
    GaussianBlockFeasible C D (couplingCrossCovariance c) := by
  letI : IsProbabilityMeasure c.joint := c.probability
  have h := observationCovariance_posSemidef c.joint couplingObservation
    (gaussianCoupling_observation_memLp c)
  rwa [gaussianCoupling_covariance_blocks hC hD c] at h

/-- The cost of any coupling is the mean cost plus the trace cross-covariance
expression. This is independent of Gaussianity of the original coupling. -/
theorem gaussianCoupling_cost_crossCovariance {m n : EuclideanSpace ℝ ι}
    {C D : Matrix ι ι ℝ} (hC : C.PosSemidef) (hD : D.PosSemidef)
    (c : ProbabilityCoupling (multivariateGaussian m C) (multivariateGaussian n D)) :
    quadraticCouplingCost c = ENNReal.ofReal
      (‖m-n‖^2 + Matrix.trace C + Matrix.trace D - 2*Matrix.trace (couplingCrossCovariance c)) := by
  letI : IsProbabilityMeasure c.joint := c.probability
  have hm (i : ι) : observationMean c.joint couplingObservation (Sum.inl i) = m i :=
    congrArg (fun v : EuclideanSpace ℝ ι => v i) (gaussianCoupling_mean_left c)
  have hn (i : ι) : observationMean c.joint couplingObservation (Sum.inr i) = n i :=
    congrArg (fun v : EuclideanSpace ℝ ι => v i) (gaussianCoupling_mean_right c)
  have hc (i : ι) : observationCovariance c.joint couplingObservation (Sum.inl i) (Sum.inl i) = C i i :=
    congrArg (fun A : Matrix ι ι ℝ => A i i) (gaussianCoupling_covariance_left hC c)
  have hd (i : ι) : observationCovariance c.joint couplingObservation (Sum.inr i) (Sum.inr i) = D i i :=
    congrArg (fun A : Matrix ι ι ℝ => A i i) (gaussianCoupling_covariance_right hD c)
  have he := observation_selection_cost c.joint couplingObservation
    (gaussianCoupling_observation_memLp c) (Sum.inl : ι → ι ⊕ ι) Sum.inr
  rw [quadraticCouplingCost_eq_ofReal c IsGaussian.memLp_two_id IsGaussian.memLp_two_id]
  apply congrArg ENNReal.ofReal
  change (∫ z, ‖(WithLp.toLp 2 (fun i => couplingObservation (Sum.inl i) z-
    couplingObservation (Sum.inr i) z) : EuclideanSpace ℝ ι)‖^2 ∂c.joint) = _
  rw [he]
  simp only [hm,hn,hc,hd,PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs,
    Matrix.trace,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum]
  rfl

noncomputable def gaussianBlockMean (m n : EuclideanSpace ℝ ι) : EuclideanSpace ℝ (ι ⊕ ι) :=
  WithLp.toLp 2 (Sum.elim m n)

/-- Conversely, each feasible block covariance is realized by an actual
Gaussian coupling with the requested marginal measures. -/
noncomputable def gaussianBlockCoupling (m n : EuclideanSpace ℝ ι)
    (C D K : Matrix ι ι ℝ) (h : GaussianBlockFeasible C D K) :
    ProbabilityCoupling (multivariateGaussian m C) (multivariateGaussian n D) where
  joint := (multivariateGaussian (gaussianBlockMean m n)
    (Matrix.fromBlocks C K (Matrix.transpose K) D)).map gaussianPairSelect
  probability := by infer_instance
  fst_map := by
    rw [Measure.map_map measurable_fst (by fun_prop)]
    change (multivariateGaussian (gaussianBlockMean m n)
      (Matrix.fromBlocks C K (Matrix.transpose K) D)).map (gaussianSelectCLM Sum.inl) = _
    rw [multivariateGaussian_map_select _ h]
    rfl
  snd_map := by
    rw [Measure.map_map measurable_snd (by fun_prop)]
    change (multivariateGaussian (gaussianBlockMean m n)
      (Matrix.fromBlocks C K (Matrix.transpose K) D)).map (gaussianSelectCLM Sum.inr) = _
    rw [multivariateGaussian_map_select _ h]
    rfl

instance gaussianBlockCoupling_isGaussian (m n : EuclideanSpace ℝ ι)
    (C D K : Matrix ι ι ℝ) (h : GaussianBlockFeasible C D K) :
    IsGaussian (gaussianBlockCoupling m n C D K h).joint := by
  change IsGaussian ((multivariateGaussian _ _).map gaussianPairSelect)
  infer_instance

theorem gaussianBlockCoupling_crossCovariance (m n : EuclideanSpace ℝ ι)
    (C D K : Matrix ι ι ℝ) (h : GaussianBlockFeasible C D K) :
    couplingCrossCovariance (gaussianBlockCoupling m n C D K h) = K := by
  ext i j
  change cov[couplingObservation (Sum.inl i),couplingObservation (Sum.inr j);
    (multivariateGaussian (gaussianBlockMean m n)
      (Matrix.fromBlocks C K (Matrix.transpose K) D)).map gaussianPairSelect] = _
  rw [covariance_map_fun (couplingObservation_measurable _).aestronglyMeasurable
    (couplingObservation_measurable _).aestronglyMeasurable (by fun_prop)]
  change cov[fun x : EuclideanSpace ℝ (ι ⊕ ι) => x (Sum.inl i),fun x => x (Sum.inr j);
    multivariateGaussian (gaussianBlockMean m n) (Matrix.fromBlocks C K (Matrix.transpose K) D)] = _
  exact covariance_eval_multivariateGaussian h _ _

/-- Genuine transport reduced to a finite covariance optimization. Finiteness
and singular cases are handled by the same actual probability couplings. -/
theorem wasserstein2Sq_block_covariance_reduction (m n : EuclideanSpace ℝ ι)
    {C D : Matrix ι ι ℝ} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    wasserstein2Sq (multivariateGaussian m C) (multivariateGaussian n D) =
      ⨅ K : {K : Matrix ι ι ℝ // GaussianBlockFeasible C D K},
        ENNReal.ofReal (‖m-n‖^2+Matrix.trace C+Matrix.trace D-2*Matrix.trace K.val) := by
  apply le_antisymm
  · apply le_iInf
    intro K
    have h := wasserstein2Sq_le_cost (gaussianBlockCoupling m n C D K.val K.property)
    rw [gaussianCoupling_cost_crossCovariance hC hD,gaussianBlockCoupling_crossCovariance] at h
    exact h
  · apply le_iInf
    intro c
    rw [gaussianCoupling_cost_crossCovariance hC hD]
    exact iInf_le (fun K : {K : Matrix ι ι ℝ // GaussianBlockFeasible C D K} =>
      ENNReal.ofReal (‖m-n‖^2+Matrix.trace C+Matrix.trace D-2*Matrix.trace K.val))
      ⟨couplingCrossCovariance c,couplingCrossCovariance_feasible hC hD c⟩

end Mukanov

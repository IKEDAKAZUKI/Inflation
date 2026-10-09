import Mukanov.QSI.GaussianMoments

namespace Mukanov
open MeasureTheory ProbabilityTheory

/-- The joint rank-one Gaussian realizes the common-noise upper bound. Its
covariance may be singular; no inverse or positive-variance premise is used. -/
theorem gaussianReal_wasserstein_stddev_upper (m n s t : ℝ) :
    (wasserstein2Sq (gaussianReal m (s^2).toNNReal)
      (gaussianReal n (t^2).toNNReal)).toReal ≤ (m-n)^2+(s-t)^2 := by
  let C : Mat2 := Matrix.vecMulVec ![s,t] ![s,t]
  have hC : C.PosSemidef := by
    simpa [C] using Matrix.posSemidef_vecMulVec_self_star (![s,t] : Quad → ℝ)
  have h := gaussian_marginals_transport_upper (WithLp.toLp 2 ![m,n]) hC 0 1
  have h' : (wasserstein2Sq (gaussianReal m (s^2).toNNReal)
      (gaussianReal n (t^2).toNNReal)).toReal ≤ (m-n)^2+s^2+t^2-2*s*t := by
    simpa [C,Matrix.vecMulVec,pow_two,mul_assoc] using h
  nlinarith

/-- Every coupling, not only Gaussian couplings, has the scalar Gaussian
cost lower bound. Zero variances are included. -/
theorem gaussianReal_coupling_cost_lower (m n : ℝ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (c : ProbabilityCoupling (gaussianReal m (s^2).toNNReal) (gaussianReal n (t^2).toNNReal)) :
    ENNReal.ofReal ((m-n)^2+(s-t)^2) ≤ quadraticCouplingCost c := by
  letI : IsProbabilityMeasure c.joint := c.probability
  have hm := IsGaussian.memLp_two_id (μ := gaussianReal m (s^2).toNNReal)
  have hn := IsGaussian.memLp_two_id (μ := gaussianReal n (t^2).toNNReal)
  have hx : MemLp (fun z : ℝ×ℝ => z.1) 2 c.joint := by
    have h := hm; rw [← c.fst_map] at h
    exact h.comp_of_map measurable_fst.aemeasurable
  have hy : MemLp (fun z : ℝ×ℝ => z.2) 2 c.joint := by
    have h := hn; rw [← c.snd_map] at h
    exact h.comp_of_map measurable_snd.aemeasurable
  have hmx : (∫ z : ℝ×ℝ, z.1 ∂c.joint) = m := by
    have h := integral_map (μ := c.joint) (φ := Prod.fst) measurable_fst.aemeasurable
      (f := fun x : ℝ => x) (by fun_prop)
    rw [c.fst_map,integral_id_gaussianReal] at h
    exact h.symm
  have hmy : (∫ z : ℝ×ℝ, z.2 ∂c.joint) = n := by
    have h := integral_map (μ := c.joint) (φ := Prod.snd) measurable_snd.aemeasurable
      (f := fun x : ℝ => x) (by fun_prop)
    rw [c.snd_map,integral_id_gaussianReal] at h
    exact h.symm
  have hvx : Var[fun z : ℝ×ℝ => z.1;c.joint] = s^2 := by
    have h := variance_id_map (μ := c.joint) measurable_fst.aemeasurable
    rw [c.fst_map,variance_id_gaussianReal] at h
    simpa only [Real.coe_toNNReal _ (sq_nonneg s)] using h.symm
  have hvy : Var[fun z : ℝ×ℝ => z.2;c.joint] = t^2 := by
    have h := variance_id_map (μ := c.joint) measurable_snd.aemeasurable
    rw [c.snd_map,variance_id_gaussianReal] at h
    simpa only [Real.coe_toNNReal _ (sq_nonneg t)] using h.symm
  have hc := covariance_sq_le_variance_mul c.joint hx hy
  rw [hvx,hvy] at hc
  have hcs : cov[fun z : ℝ×ℝ => z.1,fun z => z.2;c.joint] ≤ s*t := by
    nlinarith [mul_nonneg hs ht]
  have he := observation_difference_cost c.joint hx hy
  rw [hmx,hmy,hvx,hvy] at he
  rw [quadraticCouplingCost_eq_ofReal c hm hn]
  apply ENNReal.ofReal_le_ofReal
  simp only [Real.norm_eq_abs,sq_abs]
  nlinarith

/-- Exact scalar Gaussian W2, proved from the existing all-coupling infimum.
This is an equality theorem, never a replacement definition of W2. -/
theorem gaussianReal_wasserstein_stddev (m n : ℝ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (wasserstein2Sq (gaussianReal m (s^2).toNNReal)
      (gaussianReal n (t^2).toNNReal)).toReal = (m-n)^2+(s-t)^2 := by
  apply le_antisymm (gaussianReal_wasserstein_stddev_upper m n s t)
  have hl : ENNReal.ofReal ((m-n)^2+(s-t)^2) ≤
      wasserstein2Sq (gaussianReal m (s^2).toNNReal) (gaussianReal n (t^2).toNNReal) :=
    le_iInf (fun c => gaussianReal_coupling_cost_lower m n hs ht c)
  have hf := wasserstein2Sq_ne_top
    (IsGaussian.memLp_two_id (μ := gaussianReal m (s^2).toNNReal))
    (IsGaussian.memLp_two_id (μ := gaussianReal n (t^2).toNNReal))
  have h := ENNReal.toReal_mono hf hl
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ (m-n)^2+(s-t)^2)] using h

/-- Variance-parameter form, including v=0 and w=0. -/
theorem gaussianReal_wasserstein_exact (m n : ℝ) (v w : NNReal) :
    (wasserstein2Sq (gaussianReal m v) (gaussianReal n w)).toReal =
      (m-n)^2+(Real.sqrt v-Real.sqrt w)^2 := by
  have h := gaussianReal_wasserstein_stddev m n (Real.sqrt_nonneg (v:ℝ)) (Real.sqrt_nonneg (w:ℝ))
  simpa only [Real.sq_sqrt v.coe_nonneg,Real.sq_sqrt w.coe_nonneg,Real.toNNReal_coe] using h

/-- The same identity in ENNReal keeps the original transport object visible. -/
theorem gaussianReal_wasserstein_exact_ennreal (m n : ℝ) (v w : NNReal) :
    wasserstein2Sq (gaussianReal m v) (gaussianReal n w) =
      ENNReal.ofReal ((m-n)^2+(Real.sqrt v-Real.sqrt w)^2) := by
  have hf := wasserstein2Sq_ne_top
    (IsGaussian.memLp_two_id (μ := gaussianReal m v))
    (IsGaussian.memLp_two_id (μ := gaussianReal n w))
  rw [← ENNReal.ofReal_toReal hf,gaussianReal_wasserstein_exact]

end Mukanov

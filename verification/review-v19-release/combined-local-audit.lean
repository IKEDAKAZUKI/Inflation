import Mukanov.QSI.GaussianProjections
import Mukanov.QSI.ShellDiffusion
import Mukanov.Paper.ConcreteCompletion


namespace Mukanov
open scoped ComplexOrder Matrix.Norms.L2Operator

/-- The two-parameter shell chart preserves the exact quantum CP boundary.
It is not a replacement for identifying the manuscript Hankel amplitudes. -/
noncomputable def qsiBoundaryDiffusion (s q : ℝ) : Mat2 :=
  qsiDiffusionMatrix (3*s) (3*q) (3*(q^2+1/4)/s)

/-- A signed normalized shell has strictly positive field norm. -/
theorem qsiShell_normSq_pos_of_signed {phi pi : ℂ}
    (hW : (star phi*pi).im = (-1/2 : ℝ)) : 0 < Complex.normSq phi := by
  have hn := Complex.normSq_nonneg phi
  by_contra h
  have hz : Complex.normSq phi = 0 := le_antisymm (le_of_not_gt h) hn
  have hp : phi = 0 := Complex.normSq_eq_zero.mp hz
  norm_num [hp] at hW

/-- Preserve the relation between all three diffusion entries, rather than
checking CP on a Cartesian interval box that crosses the boundary. -/
theorem qsiShell_momentum_normSq {phi pi : ℂ}
    (hW : (star phi*pi).im = (-1/2 : ℝ)) :
    Complex.normSq pi = ((star phi*pi).re^2+1/4)/Complex.normSq phi := by
  have hs := qsiShell_normSq_pos_of_signed hW
  have h := complex_shell_gram_determinant phi pi
  rw [hW] at h
  apply (eq_div_iff hs.ne').mpr
  nlinarith

/-- Exact equality for the original amplitudes, not for nearby normalized
surrogates. Proving hW for the actual Hankel functions remains independent. -/
theorem qsiShellDiffusion_eq_boundary {phi pi : ℂ}
    (hW : (star phi*pi).im = (-1/2 : ℝ)) :
    qsiShellDiffusion phi pi =
      qsiBoundaryDiffusion (Complex.normSq phi) (star phi*pi).re := by
  unfold qsiShellDiffusion qsiShellQQ qsiShellQP qsiShellPP qsiBoundaryDiffusion
  rw [qsiShell_momentum_normSq hW]
  congr 1
  ring

theorem qsiBoundaryDiffusion_det {s : ℝ} (hs : 0 < s) (q : ℝ) :
    Matrix.det (qsiBoundaryDiffusion s q) = (9/4 : ℝ) := by
  simp [qsiBoundaryDiffusion,qsiDiffusionMatrix,Mat2.ofEntries,Matrix.det_fin_two]
  field_simp [hs.ne']
  ring

/-- A real Gram factor for the normalized boundary chart. -/
noncomputable def qsiBoundaryRealFactor (s q : ℝ) : Mat2 :=
  Mat2.ofEntries (Real.sqrt s) 0 (q/Real.sqrt s) (1/(2*Real.sqrt s))

theorem qsiBoundaryDiffusion_real_factor {s : ℝ} (hs : 0 < s) (q : ℝ) :
    qsiBoundaryDiffusion s q =
      (3:ℝ) • (qsiBoundaryRealFactor s q * (qsiBoundaryRealFactor s q).transpose) := by
  have hr := Real.sq_sqrt hs.le
  have hn := (Real.sqrt_pos.mpr hs).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qsiBoundaryDiffusion,qsiBoundaryRealFactor,qsiDiffusionMatrix,
      Mat2.ofEntries,Matrix.mul_apply,Matrix.transpose_apply,Mat2.transpose,Matrix.vecMul,dotProduct,Fin.sum_univ_two] <;>
    field_simp [hs.ne',hn] <;> (try simp only [← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im]) <;> nlinarith [hr]

noncomputable def qsiBoundaryComplexVector (s q : ℝ) : Quad → ℂ :=
  ![(Real.sqrt s : ℂ), (q/Real.sqrt s : ℝ) - (1/(2*Real.sqrt s) : ℝ)*Complex.I]

/-- Exact rank-one microscopic CP factorization, including its sign. -/
theorem qsiBoundaryDiffusion_cp_factor {s : ℝ} (hs : 0 < s) (q : ℝ) :
    qsiInfinitesimalCP (qsiBoundaryDiffusion s q) =
      (3:ℂ) • Matrix.vecMulVec (qsiBoundaryComplexVector s q)
        (star (qsiBoundaryComplexVector s q)) := by
  have hr := Real.sq_sqrt hs.le
  have hn := (Real.sqrt_pos.mpr hs).ne'
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [qsiInfinitesimalCP,qsiBoundaryDiffusion,qsiBoundaryComplexVector,
      qsiDiffusionMatrix,Mat2.ofEntries,Mat2.omega,complexify2,Matrix.vecMulVec,
      Complex.mul_re,Complex.mul_im] <;>
    field_simp [hs.ne',hn] <;> (try simp only [← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im]) <;> nlinarith [hr]

theorem qsiBoundaryDiffusion_cp {s : ℝ} (hs : 0 < s) (q : ℝ) :
    (qsiInfinitesimalCP (qsiBoundaryDiffusion s q)).PosSemidef := by
  rw [qsiBoundaryDiffusion_cp_factor hs]
  exact (Matrix.posSemidef_vecMulVec_self_star _).smul (by norm_num : (0:ℂ) ≤ 3)

theorem qsiBoundaryDiffusion_posSemidef {s : ℝ} (hs : 0 < s) (q : ℝ) :
    (qsiBoundaryDiffusion s q).PosSemidef := by
  rw [qsiBoundaryDiffusion_real_factor hs]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,Mat2.transpose] using
    (Matrix.posSemidef_self_mul_conjTranspose (qsiBoundaryRealFactor s q)).smul
      (by norm_num : (0:ℝ) ≤ 3)

/-- The Cartesian-box obstruction is a proved regression, not a numerical
counterexample to the original physical diffusion. -/
theorem qsiBoundaryDiffusion_lower_pp_not_cp {s e : ℝ} (hs : 0 < s) (he : 0 < e) (q : ℝ) :
    ¬(qsiInfinitesimalCP (qsiDiffusionMatrix (3*s) (3*q) (3*(q^2+1/4)/s-e))).PosSemidef := by
  intro h
  have hd := h.det_nonneg
  rw [qsiInfinitesimalCP_det] at hd
  have hr : Matrix.det (qsiDiffusionMatrix (3*s) (3*q) (3*(q^2+1/4)/s-e)) - 9/4 = -3*s*e := by
    simp [qsiDiffusionMatrix,Mat2.ofEntries,Matrix.det_fin_two]
    field_simp [hs.ne']
    ring
  rw [hr] at hd
  have hreal : (0:ℝ) ≤ -3*s*e := by exact_mod_cast hd
  nlinarith [mul_pos hs he]

end Mukanov


namespace Mukanov
open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

noncomputable def observationMean (ρ : Measure Ω) (X : ι → Ω → ℝ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => ∫ z, X i z ∂ρ)
noncomputable def observationCovariance (ρ : Measure Ω) (X : ι → Ω → ℝ) : Matrix ι ι ℝ :=
  fun i j => cov[X i, X j; ρ]

/-- The actual covariance of any finite L2 observation family is PSD.
Gaussianity is not assumed for the original joint distribution. -/
theorem observationCovariance_posSemidef (ρ : Measure Ω) [IsFiniteMeasure ρ]
    (X : ι → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 ρ) :
    (observationCovariance ρ X).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rw [Matrix.IsHermitian.ext_iff]
    intro i j
    simpa [observationCovariance] using (covariance_comm (X j) (X i) (μ := ρ))
  · intro r
    have h := covarianceBilin_self_nonneg (μ := ρ.map (fun z => WithLp.toLp 2 (fun i => X i z)))
      (WithLp.toLp 2 r : EuclideanSpace ℝ ι)
    rw [covarianceBilin_apply_pi hX] at h
    simpa [observationCovariance,Matrix.mulVec,dotProduct,Finset.mul_sum,
      mul_assoc,mul_left_comm,mul_comm] using h

/-- Pairwise second-moment cost for arbitrary observations. -/
theorem observation_difference_cost (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    {X Y : Ω → ℝ} (hX : MemLp X 2 ρ) (hY : MemLp Y 2 ρ) :
    (∫ z, (X z-Y z)^2 ∂ρ) =
      ((∫ z, X z ∂ρ)-(∫ z, Y z ∂ρ))^2 + Var[X;ρ]+Var[Y;ρ]-2*cov[X,Y;ρ] := by
  have hv := variance_eq_sub (hX.sub hY)
  rw [variance_sub hX hY] at hv
  simp only [Pi.pow_apply,Pi.sub_apply] at hv
  rw [integral_sub (hX.integrable (by norm_num)) (hY.integrable (by norm_num))] at hv
  linarith

/-- Vector quadratic cost depends only on the complete first two moments. -/
theorem observation_selection_cost (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (X : ι → Ω → ℝ)
    (hX : ∀ i, MemLp (X i) 2 ρ) (sel other : κ → ι) :
    (∫ z, ‖(WithLp.toLp 2 (fun j => X (sel j) z-X (other j) z) : EuclideanSpace ℝ κ)‖^2 ∂ρ) =
      ∑ j, ((observationMean ρ X (sel j)-observationMean ρ X (other j))^2 +
        observationCovariance ρ X (sel j) (sel j)+observationCovariance ρ X (other j) (other j)-
        2*observationCovariance ρ X (sel j) (other j)) := by
  simp only [PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs]
  have hi (j : κ) : Integrable (fun z => (X (sel j) z-X (other j) z)^2) ρ :=
    ((hX (sel j)).sub (hX (other j))).integrable_sq
  rw [integral_finsetSum Finset.univ (fun j _ => hi j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [observation_difference_cost ρ (hX (sel j)) (hX (other j))]
  simp [observationMean,observationCovariance,covariance_self (hX (sel j)).aemeasurable,
    covariance_self (hX (other j)).aemeasurable]

/-- The cross covariance obeys Cauchy--Schwarz, proved from actual joint PSD. -/
theorem covariance_sq_le_variance_mul (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    {X Y : Ω → ℝ} (hX : MemLp X 2 ρ) (hY : MemLp Y 2 ρ) :
    cov[X,Y;ρ] ^ 2 ≤ Var[X;ρ]*Var[Y;ρ] := by
  let F : Quad → Ω → ℝ := fun i => if i=0 then X else Y
  have hF : ∀ i, MemLp (F i) 2 ρ := by
    intro i; fin_cases i <;> simp [F,hX,hY]
  have hd := (observationCovariance_posSemidef ρ F hF).det_nonneg
  simp [observationCovariance,F,Matrix.det_fin_two,covariance_self hX.aemeasurable,
    covariance_self hY.aemeasurable,covariance_comm (X := Y) (Y := X)] at hd
  nlinarith

end Mukanov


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


namespace Mukanov
open scoped Matrix.Norms.L2Operator

/-- Closed rational enclosures. Every operation below is checked in Lean. -/
def RationalBound (l u x : ℝ) : Prop := l ≤ x ∧ x ≤ u

lemma rationalBound_add {a b c d l u x y : ℝ}
    (hx : RationalBound a b x) (hy : RationalBound c d y)
    (hl : l ≤ a+c) (hu : b+d ≤ u) : RationalBound l u (x+y) := by
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

lemma rationalBound_neg {a b l u x : ℝ} (hx : RationalBound a b x)
    (hl : l ≤ -b) (hu : -a ≤ u) : RationalBound l u (-x) := by
  constructor <;> linarith [hx.1,hx.2]

lemma rationalBound_mul {a b c d l u x y : ℝ}
    (hx : RationalBound a b x) (hy : RationalBound c d y)
    (hlac : l ≤ a*c) (hlad : l ≤ a*d) (hlbc : l ≤ b*c) (hlbd : l ≤ b*d)
    (huac : a*c ≤ u) (huad : a*d ≤ u) (hubc : b*c ≤ u) (hubd : b*d ≤ u) :
    RationalBound l u (x*y) := by
  have ha : RationalBound l u (a*y) := by
    rcases le_total 0 a with h | h
    · exact ⟨hlac.trans (mul_le_mul_of_nonneg_left hy.1 h),
        (mul_le_mul_of_nonneg_left hy.2 h).trans huad⟩
    · exact ⟨hlad.trans (mul_le_mul_of_nonpos_left hy.2 h),
        (mul_le_mul_of_nonpos_left hy.1 h).trans huac⟩
  have hb : RationalBound l u (b*y) := by
    rcases le_total 0 b with h | h
    · exact ⟨hlbc.trans (mul_le_mul_of_nonneg_left hy.1 h),
        (mul_le_mul_of_nonneg_left hy.2 h).trans hubd⟩
    · exact ⟨hlbd.trans (mul_le_mul_of_nonpos_left hy.2 h),
        (mul_le_mul_of_nonpos_left hy.1 h).trans hubc⟩
  rcases le_total 0 y with h | h
  · exact ⟨ha.1.trans (mul_le_mul_of_nonneg_right hx.1 h),
      (mul_le_mul_of_nonneg_right hx.2 h).trans hb.2⟩
  · exact ⟨hb.1.trans (mul_le_mul_of_nonpos_right hx.2 h),
      (mul_le_mul_of_nonpos_right hx.1 h).trans ha.2⟩

lemma rationalBound_inv_pos {a b l u x : ℝ}
    (hx : RationalBound a b x) (ha : 0 < a)
    (hl : l ≤ 1/b) (hu : 1/a ≤ u) : RationalBound l u (1/x) := by
  exact ⟨hl.trans (one_div_le_one_div_of_le (ha.trans_le hx.1) hx.2),
    (one_div_le_one_div_of_le ha hx.1).trans hu⟩

noncomputable def expTaylor18 (x : ℝ) : ℝ := ∑ k ∈ Finset.range 18, x^k/k.factorial
noncomputable def expRemainder18 (x : ℝ) : ℝ := |x|^18*(19/((Nat.factorial 18 : ℝ)*18))

/-- Finite Taylor certificates retain an analytic remainder, not agreement
between two floating-point computations. -/
lemma rationalBound_exp {a b l u x : ℝ} (hx : RationalBound a b x)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hl : l ≤ expTaylor18 a-expRemainder18 a)
    (hu : expTaylor18 b+expRemainder18 b ≤ u) : RationalBound l u (Real.exp x) := by
  have hea := Real.exp_bound ha (by norm_num : 0 < (18:ℕ))
  have heb := Real.exp_bound hb (by norm_num : 0 < (18:ℕ))
  change |Real.exp a-expTaylor18 a| ≤ expRemainder18 a at hea
  change |Real.exp b-expTaylor18 b| ≤ expRemainder18 b at heb
  constructor
  · apply le_trans _ (Real.exp_le_exp.mpr hx.1)
    linarith [(abs_le.mp hea).1]
  · apply le_trans (Real.exp_le_exp.mpr hx.2)
    linarith [(abs_le.mp heb).2]

lemma exp_eq_half_square (x : ℝ) : Real.exp x = Real.exp (x/2)*Real.exp (x/2) := by
  rw [← Real.exp_add]
  congr 1
  ring

lemma qsiFastVector_norm_sq_rational (mu : ℝ) :
    ‖qsiFastVector mu‖^2 = (qsiLambdaSlow mu^2+mu^2)/qsiGap mu^2 := by
  simp [qsiFastVector,qsiFastRow,PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs,
    Fin.sum_univ_two,div_pow]
  ring

lemma qsiEigenDiffusion_fast_entry (mu a b c : ℝ) :
    qsiEigenDiffusion mu a b c 1 1 =
      (qsiLambdaSlow mu^2*a-2*qsiLambdaSlow mu*b+c)/qsiGap mu^2 := by
  simp [qsiEigenDiffusion,qsiEigenPInv,qsiDiffusionMatrix,Mat2.ofEntries,
    Matrix.mul_apply,Matrix.transpose_apply,Mat2.transpose,Fin.sum_univ_two,div_pow]
  ring

lemma qsiH_neg_form (alpha t : ℝ) :
    qsiH alpha t = (1-Real.exp (alpha*t))/(-alpha) := by
  unfold qsiH
  ring

end Mukanov


namespace Mukanov
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 2400000 in
/-- Rational box certificate on the normalized shell chart. This does NOT
assert that actual Hankel amplitudes lie in the displayed box. -/
theorem qsiBoundaryBenchmark_enclosures (s q : ℝ)
    (hs : RationalBound (46579622/100000) (46579623/100000) s)
    (hq : RationalBound (-10956191/1000000) (-10956190/1000000) q) :
    let a := 3*s
    let b := 3*q
    let c := 3*(q^2+1/4)/s
    let V := qsiStationaryFieldVariance (1/5) a b c
    0 < V ∧
    (1/5)*qsiEigenDiffusion (1/5) a b c 1 1/(-2*qsiLambdaFast (1/5)*V) ≤
      3*‖qsiFastVector (1/5)‖^2/V ∧
    qsiActualSlowUpperSq (1/5) 1 a b c V (1/10) ≤ (3/4)*(1/1000000) ∧
    (29/10 : ℝ) ≤ qsiEBWitness (1/5) a b c (1/10) ∧
    qsiEBWitness (1/5) a b c (3/10) ≤ -(2/5) ∧
    (7/5)*(1/1000000) ≤ 20*‖qsiFastVector (1/5)‖^2*Real.exp (2*qsiLambdaFast (1/5)*(3/10))/V := by
  have hmu : (0:ℝ) < 1/5 := by norm_num
  have hlight : (1/5:ℝ) < 3/2 := by norm_num
  have hspos : 0 < s := by linarith [hs.1]
  let z0 : ℝ := s
  have hz0 : RationalBound (23289811/50000) (46579623/100000) z0 := by
    dsimp only [z0]
    convert hs using 1 <;> norm_num
  let z1 : ℝ := q
  have hz1 : RationalBound (-10956191/1000000) (-1095619/100000) z1 := by
    dsimp only [z1]
    convert hq using 1 <;> norm_num
  let z2 : ℝ := (1/5)
  have hz2 : RationalBound (1/5) (1/5) z2 := by
    dsimp only [z2]
    constructor <;> norm_num
  let z3 : ℝ := 2
  have hz3 : RationalBound 2 2 z3 := by
    dsimp only [z3]
    constructor <;> norm_num
  let z4 : ℝ := 3
  have hz4 : RationalBound 3 3 z4 := by
    dsimp only [z4]
    constructor <;> norm_num
  let z5 : ℝ := qsiGap (1/5)
  have hz5 : RationalBound (2973213749463/1000000000000) (371651718683/125000000000) z5 := by
    dsimp only [z5]
    have h := Real.sq_sqrt (show (0:ℝ) ≤ 9-4*(1/5:ℝ)^2 by norm_num)
    have hn := Real.sqrt_nonneg (9-4*(1/5:ℝ)^2)
    unfold qsiGap
    constructor <;> nlinarith
  let z6 : ℝ := -z4
  have hz6 : RationalBound (-3) (-3) z6 := by
    dsimp only [z6]
    exact rationalBound_neg hz4 (by norm_num) (by norm_num)
  let z7 : ℝ := z6+z5
  have hz7 : RationalBound (-26786250537/1000000000000) (-3348281317/125000000000) z7 := by
    dsimp only [z7]
    exact rationalBound_add hz6 hz5 (by norm_num) (by norm_num)
  let z8 : ℝ := 1/z3
  have hz8 : RationalBound (1/2) (1/2) z8 := by
    dsimp only [z8]
    exact rationalBound_inv_pos hz3 (by norm_num) (by norm_num) (by norm_num)
  let z9 : ℝ := z7*z8
  have hz9 : RationalBound (-26786250537/2000000000000) (-3348281317/250000000000) z9 := by
    dsimp only [z9]
    exact rationalBound_mul hz7 hz8
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z10 : ℝ := qsiLambdaSlow (1/5)
  have hz10 : RationalBound (-26786250537/2000000000000) (-3348281317/250000000000) z10 := by
    dsimp only [z10]
    change RationalBound _ _ ((-3+qsiGap (1/5))/2)
    convert hz9 using 1 <;> dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9] <;> ring_nf
  let z11 : ℝ := -z4
  have hz11 : RationalBound (-3) (-3) z11 := by
    dsimp only [z11]
    exact rationalBound_neg hz4 (by norm_num) (by norm_num)
  let z12 : ℝ := -z5
  have hz12 : RationalBound (-371651718683/125000000000) (-2973213749463/1000000000000) z12 := by
    dsimp only [z12]
    exact rationalBound_neg hz5 (by norm_num) (by norm_num)
  let z13 : ℝ := z11+z12
  have hz13 : RationalBound (-746651718683/125000000000) (-5973213749463/1000000000000) z13 := by
    dsimp only [z13]
    exact rationalBound_add hz11 hz12 (by norm_num) (by norm_num)
  let z14 : ℝ := 1/z3
  have hz14 : RationalBound (1/2) (1/2) z14 := by
    dsimp only [z14]
    exact rationalBound_inv_pos hz3 (by norm_num) (by norm_num) (by norm_num)
  let z15 : ℝ := z13*z14
  have hz15 : RationalBound (-746651718683/250000000000) (-5973213749463/2000000000000) z15 := by
    dsimp only [z15]
    exact rationalBound_mul hz13 hz14
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z16 : ℝ := qsiLambdaFast (1/5)
  have hz16 : RationalBound (-746651718683/250000000000) (-5973213749463/2000000000000) z16 := by
    dsimp only [z16]
    change RationalBound _ _ ((-3-qsiGap (1/5))/2)
    convert hz15 using 1 <;> dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15] <;> ring_nf
  let z17 : ℝ := z4*z0
  have hz17 : RationalBound (69869433/50000) (139738869/100000) z17 := by
    dsimp only [z17]
    exact rationalBound_mul hz4 hz0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z18 : ℝ := z4*z1
  have hz18 : RationalBound (-32868573/1000000) (-3286857/100000) z18 := by
    dsimp only [z18]
    exact rationalBound_mul hz4 hz1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z19 : ℝ := z1*z1
  have hz19 : RationalBound (1200380993161/10000000000) (120038121228481/1000000000000) z19 := by
    dsimp only [z19]
    exact rationalBound_mul hz1 hz1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z20 : ℝ := (1/4)
  have hz20 : RationalBound (1/4) (1/4) z20 := by
    dsimp only [z20]
    constructor <;> norm_num
  let z21 : ℝ := z19+z20
  have hz21 : RationalBound (1202880993161/10000000000) (120288121228481/1000000000000) z21 := by
    dsimp only [z21]
    exact rationalBound_add hz19 hz20 (by norm_num) (by norm_num)
  let z22 : ℝ := z4*z21
  have hz22 : RationalBound (3608642979483/10000000000) (360864363685443/1000000000000) z22 := by
    dsimp only [z22]
    exact rationalBound_mul hz4 hz21
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z23 : ℝ := 1/z0
  have hz23 : RationalBound (42937230299/20000000000000) (42937231221/20000000000000) z23 := by
    dsimp only [z23]
    exact rationalBound_inv_pos hz0 (by norm_num) (by norm_num) (by norm_num)
  let z24 : ℝ := z22*z23
  have hz24 : RationalBound (15494513467693/20000000000000) (15494516622981/20000000000000) z24 := by
    dsimp only [z24]
    exact rationalBound_mul hz22 hz23
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z25 : ℝ := z2*z2
  have hz25 : RationalBound (1/25) (1/25) z25 := by
    dsimp only [z25]
    exact rationalBound_mul hz2 hz2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z26 : ℝ := 9
  have hz26 : RationalBound 9 9 z26 := by
    dsimp only [z26]
    constructor <;> norm_num
  let z27 : ℝ := z25+z26
  have hz27 : RationalBound (226/25) (226/25) z27 := by
    dsimp only [z27]
    exact rationalBound_add hz25 hz26 (by norm_num) (by norm_num)
  let z28 : ℝ := z27*z17
  have hz28 : RationalBound (7895245929/625000) (15790492197/1250000) z28 := by
    dsimp only [z28]
    exact rationalBound_mul hz27 hz17
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z29 : ℝ := z24+z28
  have hz29 : RationalBound (252663364241467693/20000000000000) (252663369668622981/20000000000000) z29 := by
    dsimp only [z29]
    exact rationalBound_add hz24 hz28 (by norm_num) (by norm_num)
  let z30 : ℝ := 6
  have hz30 : RationalBound 6 6 z30 := by
    dsimp only [z30]
    constructor <;> norm_num
  let z31 : ℝ := z30*z18
  have hz31 : RationalBound (-98605719/500000) (-9860571/50000) z31 := by
    dsimp only [z31]
    exact rationalBound_mul hz30 hz18
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z32 : ℝ := z29+z31
  have hz32 : RationalBound (248719135481467693/20000000000000) (248719141268622981/20000000000000) z32 := by
    dsimp only [z32]
    exact rationalBound_add hz29 hz31 (by norm_num) (by norm_num)
  let z33 : ℝ := z2*z2
  have hz33 : RationalBound (1/25) (1/25) z33 := by
    dsimp only [z33]
    exact rationalBound_mul hz2 hz2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z34 : ℝ := z30*z33
  have hz34 : RationalBound (6/25) (6/25) z34 := by
    dsimp only [z34]
    exact rationalBound_mul hz30 hz33
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z35 : ℝ := 1/z34
  have hz35 : RationalBound (208333333333333/50000000000000) (416666666666667/100000000000000) z35 := by
    dsimp only [z35]
    exact rationalBound_inv_pos hz34 (by norm_num) (by norm_num) (by norm_num)
  let z36 : ℝ := z32*z35
  have hz36 : RationalBound (259082432793195099/5000000000000) (5181648776429649583/100000000000000) z36 := by
    dsimp only [z36]
    exact rationalBound_mul hz32 hz35
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z37 : ℝ := z2*z36
  have hz37 : RationalBound (259082432793195099/25000000000000) (1036329755285929917/100000000000000) z37 := by
    dsimp only [z37]
    exact rationalBound_mul hz2 hz36
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z38 : ℝ := qsiStationaryFieldVariance (1/5) (3*s) (3*q) (3*(q^2+1/4)/s)
  have hz38 : RationalBound (259082432793195099/25000000000000) (1036329755285929917/100000000000000) z38 := by
    dsimp only [z38]
    change RationalBound _ _ ((1/5)*((3*(q^2+1/4)/s+((1/5)^2+9)*(3*s)+6*(3*q))/(6*(1/5)^2)))
    simp only [pow_two]
    convert hz37 using 1 <;> dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37] <;> ring_nf
  let z39 : ℝ := z10*z10
  have hz39 : RationalBound (4484395111/25000000000000) (8968790223/50000000000000) z39 := by
    dsimp only [z39]
    exact rationalBound_mul hz10 hz10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z40 : ℝ := z2*z2
  have hz40 : RationalBound (1/25) (1/25) z40 := by
    dsimp only [z40]
    exact rationalBound_mul hz2 hz2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z41 : ℝ := z39+z40
  have hz41 : RationalBound (1004484395111/25000000000000) (2008968790223/50000000000000) z41 := by
    dsimp only [z41]
    exact rationalBound_add hz39 hz40 (by norm_num) (by norm_num)
  let z42 : ℝ := z5*z5
  have hz42 : RationalBound (883999999999583/100000000000000) (442000000000089/50000000000000) z42 := by
    dsimp only [z42]
    exact rationalBound_mul hz5 hz5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z43 : ℝ := 1/z42
  have hz43 : RationalBound (11312217194567/100000000000000) (707013574661/6250000000000) z43 := by
    dsimp only [z43]
    exact rationalBound_inv_pos hz42 (by norm_num) (by norm_num) (by norm_num)
  let z44 : ℝ := z41*z43
  have hz44 : RationalBound (454517825841/100000000000000) (454517825843/100000000000000) z44 := by
    dsimp only [z44]
    exact rationalBound_mul hz41 hz43
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z45 : ℝ := ‖qsiFastVector (1/5)‖^2
  have hz45 : RationalBound (454517825841/100000000000000) (454517825843/100000000000000) z45 := by
    dsimp only [z45]
    rw [qsiFastVector_norm_sq_rational]
    simp only [pow_two]
    convert hz44 using 1 <;> dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44] <;> ring_nf
  let z46 : ℝ := z10*z10
  have hz46 : RationalBound (4484395111/25000000000000) (8968790223/50000000000000) z46 := by
    dsimp only [z46]
    exact rationalBound_mul hz10 hz10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z47 : ℝ := z46*z17
  have hz47 : RationalBound (25065771500283/100000000000000) (12532886020603/50000000000000) z47 := by
    dsimp only [z47]
    exact rationalBound_mul hz46 hz17
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z48 : ℝ := z3*z10
  have hz48 : RationalBound (-26786250537/1000000000000) (-3348281317/125000000000) z48 := by
    dsimp only [z48]
    exact rationalBound_mul hz3 hz10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z49 : ℝ := z48*z18
  have hz49 : RationalBound (17608515015601/20000000000000) (5502661444823/6250000000000) z49 := by
    dsimp only [z49]
    exact rationalBound_mul hz48 hz18
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z50 : ℝ := -z49
  have hz50 : RationalBound (-5502661444823/6250000000000) (-17608515015601/20000000000000) z50 := by
    dsimp only [z50]
    exact rationalBound_neg hz49 (by norm_num) (by norm_num)
  let z51 : ℝ := z47+z50
  have hz51 : RationalBound (-12595362323377/20000000000000) (-62976803036799/100000000000000) z51 := by
    dsimp only [z51]
    exact rationalBound_add hz47 hz50 (by norm_num) (by norm_num)
  let z52 : ℝ := z51+z24
  have hz52 : RationalBound (724787786079/5000000000000) (7247890039053/50000000000000) z52 := by
    dsimp only [z52]
    exact rationalBound_add hz51 hz24 (by norm_num) (by norm_num)
  let z53 : ℝ := z5*z5
  have hz53 : RationalBound (883999999999583/100000000000000) (442000000000089/50000000000000) z53 := by
    dsimp only [z53]
    exact rationalBound_mul hz5 hz5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z54 : ℝ := 1/z53
  have hz54 : RationalBound (11312217194567/100000000000000) (707013574661/6250000000000) z54 := by
    dsimp only [z54]
    exact rationalBound_inv_pos hz53 (by norm_num) (by norm_num) (by norm_num)
  let z55 : ℝ := z52*z54
  have hz55 : RationalBound (1639791371219/100000000000000) (409948531621/25000000000000) z55 := by
    dsimp only [z55]
    exact rationalBound_mul hz52 hz54
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z56 : ℝ := qsiEigenDiffusion (1/5) (3*s) (3*q) (3*(q^2+1/4)/s) 1 1
  have hz56 : RationalBound (1639791371219/100000000000000) (409948531621/25000000000000) z56 := by
    dsimp only [z56]
    rw [qsiEigenDiffusion_fast_entry]
    simp only [pow_two]
    convert hz55 using 1 <;> dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55] <;> ring_nf
  let z57 : ℝ := z4*z45
  have hz57 : RationalBound (1363553477523/100000000000000) (1363553477529/100000000000000) z57 := by
    dsimp only [z57]
    exact rationalBound_mul hz4 hz45
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z58 : ℝ := 1/z38
  have hz58 : RationalBound (9649438269/100000000000000) (4824719247/50000000000000) z58 := by
    dsimp only [z58]
    exact rationalBound_inv_pos hz38 (by norm_num) (by norm_num) (by norm_num)
  let z59 : ℝ := z57*z58
  have hz59 : RationalBound (131575251/100000000000000) (26315051/20000000000000) z59 := by
    dsimp only [z59]
    exact rationalBound_mul hz57 hz58
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z60 : ℝ := z2*z56
  have hz60 : RationalBound (327958274243/100000000000000) (327958825297/100000000000000) z60 := by
    dsimp only [z60]
    exact rationalBound_mul hz2 hz56
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z61 : ℝ := (-2)
  have hz61 : RationalBound (-2) (-2) z61 := by
    dsimp only [z61]
    constructor <;> norm_num
  let z62 : ℝ := z61*z16
  have hz62 : RationalBound (5973213749463/1000000000000) (746651718683/125000000000) z62 := by
    dsimp only [z62]
    exact rationalBound_mul hz61 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z63 : ℝ := z62*z38
  have hz63 : RationalBound (6190218999218546421/100000000000000) (6190219143252579013/100000000000000) z63 := by
    dsimp only [z63]
    exact rationalBound_mul hz62 hz38
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z64 : ℝ := 1/z63
  have hz64 : RationalBound (1615451693/100000000000000) (403862933/25000000000000) z64 := by
    dsimp only [z64]
    exact rationalBound_inv_pos hz63 (by norm_num) (by norm_num) (by norm_num)
  let z65 : ℝ := z60*z64
  have hz65 : RationalBound (5298007/100000000000000) (5298017/100000000000000) z65 := by
    dsimp only [z65]
    exact rationalBound_mul hz60 hz64
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z66 : ℝ := z3*z16
  have hz66 : RationalBound (-746651718683/125000000000) (-5973213749463/1000000000000) z66 := by
    dsimp only [z66]
    exact rationalBound_mul hz3 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z67 : ℝ := (1/10)
  have hz67 : RationalBound (1/10) (1/10) z67 := by
    dsimp only [z67]
    constructor <;> norm_num
  let z68 : ℝ := z66*z67
  have hz68 : RationalBound (-746651718683/1250000000000) (-5973213749463/10000000000000) z68 := by
    dsimp only [z68]
    exact rationalBound_mul hz66 hz67
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z69 : ℝ := Real.exp z68
  have hz69 : RationalBound (13757091683047/25000000000000) (27514183366097/50000000000000) z69 := by
    dsimp only [z69]
    exact rationalBound_exp hz68 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z70 : ℝ := z3*z16
  have hz70 : RationalBound (-746651718683/125000000000) (-5973213749463/1000000000000) z70 := by
    dsimp only [z70]
    exact rationalBound_mul hz3 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z71 : ℝ := (3/10)
  have hz71 : RationalBound (3/10) (3/10) z71 := by
    dsimp only [z71]
    constructor <;> norm_num
  let z72 : ℝ := z70*z71
  have hz72 : RationalBound (-2239955156049/1250000000000) (-17919641248389/10000000000000) z72 := by
    dsimp only [z72]
    exact rationalBound_mul hz70 hz71
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z73 : ℝ := 1/z3
  have hz73 : RationalBound (1/2) (1/2) z73 := by
    dsimp only [z73]
    exact rationalBound_inv_pos hz3 (by norm_num) (by norm_num) (by norm_num)
  let z74 : ℝ := z72*z73
  have hz74 : RationalBound (-2239955156049/2500000000000) (-17919641248389/20000000000000) z74 := by
    dsimp only [z74]
    exact rationalBound_mul hz72 hz73
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z75 : ℝ := Real.exp z74
  have hz75 : RationalBound (40820651744947/100000000000000) (20410325872477/50000000000000) z75 := by
    dsimp only [z75]
    exact rationalBound_exp hz74 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z76 : ℝ := z75*z75
  have hz76 : RationalBound (8331628044411/50000000000000) (16663256088829/100000000000000) z76 := by
    dsimp only [z76]
    exact rationalBound_mul hz75 hz75
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z77 : ℝ := Real.exp z72
  have hz77 : RationalBound (8331628044411/50000000000000) (16663256088829/100000000000000) z77 := by
    dsimp only [z77]
    rw [exp_eq_half_square]
    convert hz76 using 1 <;> dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76] <;> ring_nf
  let z78 : ℝ := -z65
  have hz78 : RationalBound (-5298017/100000000000000) (-5298007/100000000000000) z78 := by
    dsimp only [z78]
    exact rationalBound_neg hz65 (by norm_num) (by norm_num)
  let z79 : ℝ := z59+z78
  have hz79 : RationalBound (63138617/50000000000000) (986541/781250000000) z79 := by
    dsimp only [z79]
    exact rationalBound_add hz59 hz78 (by norm_num) (by norm_num)
  let z80 : ℝ := z79*z69
  have hz80 : RationalBound (69488299/100000000000000) (17372077/25000000000000) z80 := by
    dsimp only [z80]
    exact rationalBound_mul hz79 hz69
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z81 : ℝ := z65+z80
  have hz81 : RationalBound (37393153/50000000000000) (2991453/4000000000000) z81 := by
    dsimp only [z81]
    exact rationalBound_add hz65 hz80 (by norm_num) (by norm_num)
  let z82 : ℝ := 20
  have hz82 : RationalBound 20 20 z82 := by
    dsimp only [z82]
    constructor <;> norm_num
  let z83 : ℝ := z82*z45
  have hz83 : RationalBound (454517825841/5000000000000) (454517825843/5000000000000) z83 := by
    dsimp only [z83]
    exact rationalBound_mul hz82 hz45
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z84 : ℝ := z83*z77
  have hz84 : RationalBound (189343673223/12500000000000) (23667959153/1562500000000) z84 := by
    dsimp only [z84]
    exact rationalBound_mul hz83 hz77
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z85 : ℝ := 1/z38
  have hz85 : RationalBound (9649438269/100000000000000) (4824719247/50000000000000) z85 := by
    dsimp only [z85]
    exact rationalBound_inv_pos hz38 (by norm_num) (by norm_num) (by norm_num)
  let z86 : ℝ := z84*z85
  have hz86 : RationalBound (73082403/50000000000000) (146164811/100000000000000) z86 := by
    dsimp only [z86]
    exact rationalBound_mul hz84 hz85
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z87 : ℝ := z2*z2
  have hz87 : RationalBound (1/25) (1/25) z87 := by
    dsimp only [z87]
    exact rationalBound_mul hz2 hz2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z88 : ℝ := z87*z17
  have hz88 : RationalBound (69869433/1250000) (139738869/2500000) z88 := by
    dsimp only [z88]
    exact rationalBound_mul hz87 hz17
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z89 : ℝ := z24+z88
  have hz89 : RationalBound (1133405441467693/20000000000000) (1133405468622981/20000000000000) z89 := by
    dsimp only [z89]
    exact rationalBound_add hz24 hz88 (by norm_num) (by norm_num)
  let z90 : ℝ := z4*z18
  have hz90 : RationalBound (-98605719/1000000) (-9860571/100000) z90 := by
    dsimp only [z90]
    exact rationalBound_mul hz4 hz18
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z91 : ℝ := z89+z90
  have hz91 : RationalBound (-838708938532307/20000000000000) (-838708731377019/20000000000000) z91 := by
    dsimp only [z91]
    exact rationalBound_add hz89 hz90 (by norm_num) (by norm_num)
  let z92 : ℝ := z91*z91
  have hz92 : RationalBound (175858084022012153/100000000000000) (175858170893497281/100000000000000) z92 := by
    dsimp only [z92]
    exact rationalBound_mul hz91 hz91
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z93 : ℝ := z5*z5
  have hz93 : RationalBound (883999999999583/100000000000000) (442000000000089/50000000000000) z93 := by
    dsimp only [z93]
    exact rationalBound_mul hz5 hz5
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z94 : ℝ := 1/z93
  have hz94 : RationalBound (11312217194567/100000000000000) (707013574661/6250000000000) z94 := by
    dsimp only [z94]
    exact rationalBound_inv_pos hz93 (by norm_num) (by norm_num) (by norm_num)
  let z95 : ℝ := z92*z94
  have hz95 : RationalBound (994672420938707/5000000000000) (9946729122940523/50000000000000) z95 := by
    dsimp only [z95]
    exact rationalBound_mul hz92 hz94
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z96 : ℝ := z3*z10
  have hz96 : RationalBound (-26786250537/1000000000000) (-3348281317/125000000000) z96 := by
    dsimp only [z96]
    exact rationalBound_mul hz3 hz10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z97 : ℝ := z96*z67
  have hz97 : RationalBound (-26786250537/10000000000000) (-3348281317/1250000000000) z97 := by
    dsimp only [z97]
    exact rationalBound_mul hz96 hz67
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z98 : ℝ := Real.exp z97
  have hz98 : RationalBound (24933123981533/25000000000000) (99732495926143/100000000000000) z98 := by
    dsimp only [z98]
    exact rationalBound_exp hz97 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z99 : ℝ := 1
  have hz99 : RationalBound 1 1 z99 := by
    dsimp only [z99]
    constructor <;> norm_num
  let z100 : ℝ := -z98
  have hz100 : RationalBound (-99732495926143/100000000000000) (-24933123981533/25000000000000) z100 := by
    dsimp only [z100]
    exact rationalBound_neg hz98 (by norm_num) (by norm_num)
  let z101 : ℝ := z99+z100
  have hz101 : RationalBound (267504073857/100000000000000) (66876018467/25000000000000) z101 := by
    dsimp only [z101]
    exact rationalBound_add hz99 hz100 (by norm_num) (by norm_num)
  let z102 : ℝ := -z96
  have hz102 : RationalBound (3348281317/125000000000) (26786250537/1000000000000) z102 := by
    dsimp only [z102]
    exact rationalBound_neg hz96 (by norm_num) (by norm_num)
  let z103 : ℝ := 1/z102
  have hz103 : RationalBound (1866629296658549/50000000000000) (3733258593456471/100000000000000) z103 := by
    dsimp only [z103]
    exact rationalBound_inv_pos hz102 (by norm_num) (by norm_num) (by norm_num)
  let z104 : ℝ := z101*z103
  have hz104 : RationalBound (9986618824739/100000000000000) (2496654706381/25000000000000) z104 := by
    dsimp only [z104]
    exact rationalBound_mul hz101 hz103
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z105 : ℝ := z3*z16
  have hz105 : RationalBound (-746651718683/125000000000) (-5973213749463/1000000000000) z105 := by
    dsimp only [z105]
    exact rationalBound_mul hz3 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z106 : ℝ := z105*z67
  have hz106 : RationalBound (-746651718683/1250000000000) (-5973213749463/10000000000000) z106 := by
    dsimp only [z106]
    exact rationalBound_mul hz105 hz67
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z107 : ℝ := Real.exp z106
  have hz107 : RationalBound (13757091683047/25000000000000) (27514183366097/50000000000000) z107 := by
    dsimp only [z107]
    exact rationalBound_exp hz106 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z108 : ℝ := -z107
  have hz108 : RationalBound (-27514183366097/50000000000000) (-13757091683047/25000000000000) z108 := by
    dsimp only [z108]
    exact rationalBound_neg hz107 (by norm_num) (by norm_num)
  let z109 : ℝ := z99+z108
  have hz109 : RationalBound (22485816633903/50000000000000) (11242908316953/25000000000000) z109 := by
    dsimp only [z109]
    exact rationalBound_add hz99 hz108 (by norm_num) (by norm_num)
  let z110 : ℝ := -z105
  have hz110 : RationalBound (5973213749463/1000000000000) (746651718683/125000000000) z110 := by
    dsimp only [z110]
    exact rationalBound_neg hz105 (by norm_num) (by norm_num)
  let z111 : ℝ := 1/z110
  have hz111 : RationalBound (3348281317037/20000000000000) (16741406585189/100000000000000) z111 := by
    dsimp only [z111]
    exact rationalBound_inv_pos hz110 (by norm_num) (by norm_num) (by norm_num)
  let z112 : ℝ := z109*z111
  have hz112 : RationalBound (7528883973361/100000000000000) (1505776794673/20000000000000) z112 := by
    dsimp only [z112]
    exact rationalBound_mul hz109 hz111
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z113 : ℝ := (-3)
  have hz113 : RationalBound (-3) (-3) z113 := by
    dsimp only [z113]
    constructor <;> norm_num
  let z114 : ℝ := z113*z67
  have hz114 : RationalBound (-3/10) (-3/10) z114 := by
    dsimp only [z114]
    exact rationalBound_mul hz113 hz67
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z115 : ℝ := Real.exp z114
  have hz115 : RationalBound (74081822068171/100000000000000) (18520455517043/25000000000000) z115 := by
    dsimp only [z115]
    exact rationalBound_exp hz114 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z116 : ℝ := -z115
  have hz116 : RationalBound (-18520455517043/25000000000000) (-74081822068171/100000000000000) z116 := by
    dsimp only [z116]
    exact rationalBound_neg hz115 (by norm_num) (by norm_num)
  let z117 : ℝ := z99+z116
  have hz117 : RationalBound (6479544482957/25000000000000) (25918177931829/100000000000000) z117 := by
    dsimp only [z117]
    exact rationalBound_add hz99 hz116 (by norm_num) (by norm_num)
  let z118 : ℝ := -z113
  have hz118 : RationalBound 3 3 z118 := by
    dsimp only [z118]
    exact rationalBound_neg hz113 (by norm_num) (by norm_num)
  let z119 : ℝ := 1/z118
  have hz119 : RationalBound (33333333333333/100000000000000) (16666666666667/50000000000000) z119 := by
    dsimp only [z119]
    exact rationalBound_inv_pos hz118 (by norm_num) (by norm_num) (by norm_num)
  let z120 : ℝ := z117*z119
  have hz120 : RationalBound (4319696321971/50000000000000) (1079924080493/12500000000000) z120 := by
    dsimp only [z120]
    exact rationalBound_mul hz117 hz119
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z121 : ℝ := (9/4)
  have hz121 : RationalBound (9/4) (9/4) z121 := by
    dsimp only [z121]
    constructor <;> norm_num
  let z122 : ℝ := z121*z104
  have hz122 : RationalBound (11234946177831/50000000000000) (22469892357429/100000000000000) z122 := by
    dsimp only [z122]
    exact rationalBound_mul hz121 hz104
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z123 : ℝ := z122*z112
  have hz123 : RationalBound (422933031099/25000000000000) (1691732124531/100000000000000) z123 := by
    dsimp only [z123]
    exact rationalBound_mul hz122 hz112
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z124 : ℝ := z104*z112
  have hz124 : RationalBound (46992559011/6250000000000) (187970236059/25000000000000) z124 := by
    dsimp only [z124]
    exact rationalBound_mul hz104 hz112
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z125 : ℝ := z120*z120
  have hz125 : RationalBound (746391052561/100000000000000) (746391052563/100000000000000) z125 := by
    dsimp only [z125]
    exact rationalBound_mul hz120 hz120
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z126 : ℝ := -z125
  have hz126 : RationalBound (-746391052563/100000000000000) (-746391052561/100000000000000) z126 := by
    dsimp only [z126]
    exact rationalBound_neg hz125 (by norm_num) (by norm_num)
  let z127 : ℝ := z124+z126
  have hz127 : RationalBound (5489891613/100000000000000) (219595667/4000000000000) z127 := by
    dsimp only [z127]
    exact rationalBound_add hz124 hz126 (by norm_num) (by norm_num)
  let z128 : ℝ := z95*z127
  have hz128 : RationalBound (546064378139/50000000000000) (1092129308111/100000000000000) z128 := by
    dsimp only [z128]
    exact rationalBound_mul hz95 hz127
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z129 : ℝ := z123+z128
  have hz129 : RationalBound (1391930440337/50000000000000) (1391930716321/50000000000000) z129 := by
    dsimp only [z129]
    exact rationalBound_add hz123 hz128 (by norm_num) (by norm_num)
  let z130 : ℝ := z113*z67
  have hz130 : RationalBound (-3/10) (-3/10) z130 := by
    dsimp only [z130]
    exact rationalBound_mul hz113 hz67
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z131 : ℝ := Real.exp z130
  have hz131 : RationalBound (74081822068171/100000000000000) (18520455517043/25000000000000) z131 := by
    dsimp only [z131]
    exact rationalBound_exp hz130 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z132 : ℝ := z99+z131
  have hz132 : RationalBound (174081822068171/100000000000000) (43520455517043/25000000000000) z132 := by
    dsimp only [z132]
    exact rationalBound_add hz99 hz131 (by norm_num) (by norm_num)
  let z133 : ℝ := z132*z132
  have hz133 : RationalBound (303044807745743/100000000000000) (303044807745747/100000000000000) z133 := by
    dsimp only [z133]
    exact rationalBound_mul hz132 hz132
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z134 : ℝ := 4
  have hz134 : RationalBound 4 4 z134 := by
    dsimp only [z134]
    constructor <;> norm_num
  let z135 : ℝ := z134*z129
  have hz135 : RationalBound (1391930440337/12500000000000) (1391930716321/12500000000000) z135 := by
    dsimp only [z135]
    exact rationalBound_mul hz134 hz129
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z136 : ℝ := -z135
  have hz136 : RationalBound (-1391930716321/12500000000000) (-1391930440337/12500000000000) z136 := by
    dsimp only [z136]
    exact rationalBound_neg hz135 (by norm_num) (by norm_num)
  let z137 : ℝ := z133+z136
  have hz137 : RationalBound (11676374480607/4000000000000) (291909364223051/100000000000000) z137 := by
    dsimp only [z137]
    exact rationalBound_add hz133 hz136 (by norm_num) (by norm_num)
  let z138 : ℝ := z3*z10
  have hz138 : RationalBound (-26786250537/1000000000000) (-3348281317/125000000000) z138 := by
    dsimp only [z138]
    exact rationalBound_mul hz3 hz10
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z139 : ℝ := z138*z71
  have hz139 : RationalBound (-80358751611/10000000000000) (-10044843951/1250000000000) z139 := by
    dsimp only [z139]
    exact rationalBound_mul hz138 hz71
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z140 : ℝ := Real.exp z139
  have hz140 : RationalBound (99199632617067/100000000000000) (49599816308549/50000000000000) z140 := by
    dsimp only [z140]
    exact rationalBound_exp hz139 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z141 : ℝ := -z140
  have hz141 : RationalBound (-49599816308549/50000000000000) (-99199632617067/100000000000000) z141 := by
    dsimp only [z141]
    exact rationalBound_neg hz140 (by norm_num) (by norm_num)
  let z142 : ℝ := z99+z141
  have hz142 : RationalBound (400183691451/50000000000000) (800367382933/100000000000000) z142 := by
    dsimp only [z142]
    exact rationalBound_add hz99 hz141 (by norm_num) (by norm_num)
  let z143 : ℝ := -z138
  have hz143 : RationalBound (3348281317/125000000000) (26786250537/1000000000000) z143 := by
    dsimp only [z143]
    exact rationalBound_neg hz138 (by norm_num) (by norm_num)
  let z144 : ℝ := 1/z143
  have hz144 : RationalBound (1866629296658549/50000000000000) (3733258593456471/100000000000000) z144 := by
    dsimp only [z144]
    exact rationalBound_inv_pos hz143 (by norm_num) (by norm_num) (by norm_num)
  let z145 : ℝ := z142*z144
  have hz145 : RationalBound (3734973012537/12500000000000) (29879784102569/100000000000000) z145 := by
    dsimp only [z145]
    exact rationalBound_mul hz142 hz144
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z146 : ℝ := z3*z16
  have hz146 : RationalBound (-746651718683/125000000000) (-5973213749463/1000000000000) z146 := by
    dsimp only [z146]
    exact rationalBound_mul hz3 hz16
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z147 : ℝ := z146*z71
  have hz147 : RationalBound (-2239955156049/1250000000000) (-17919641248389/10000000000000) z147 := by
    dsimp only [z147]
    exact rationalBound_mul hz146 hz71
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z148 : ℝ := 1/z3
  have hz148 : RationalBound (1/2) (1/2) z148 := by
    dsimp only [z148]
    exact rationalBound_inv_pos hz3 (by norm_num) (by norm_num) (by norm_num)
  let z149 : ℝ := z147*z148
  have hz149 : RationalBound (-2239955156049/2500000000000) (-17919641248389/20000000000000) z149 := by
    dsimp only [z149]
    exact rationalBound_mul hz147 hz148
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z150 : ℝ := Real.exp z149
  have hz150 : RationalBound (40820651744947/100000000000000) (20410325872477/50000000000000) z150 := by
    dsimp only [z150]
    exact rationalBound_exp hz149 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z151 : ℝ := z150*z150
  have hz151 : RationalBound (8331628044411/50000000000000) (16663256088829/100000000000000) z151 := by
    dsimp only [z151]
    exact rationalBound_mul hz150 hz150
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z152 : ℝ := Real.exp z147
  have hz152 : RationalBound (8331628044411/50000000000000) (16663256088829/100000000000000) z152 := by
    dsimp only [z152]
    rw [exp_eq_half_square]
    convert hz151 using 1 <;> dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92,z93,z94,z95,z96,z97,z98,z99,z100,z101,z102,z103,z104,z105,z106,z107,z108,z109,z110,z111,z112,z113,z114,z115,z116,z117,z118,z119,z120,z121,z122,z123,z124,z125,z126,z127,z128,z129,z130,z131,z132,z133,z134,z135,z136,z137,z138,z139,z140,z141,z142,z143,z144,z145,z146,z147,z148,z149,z150,z151] <;> ring_nf
  let z153 : ℝ := -z152
  have hz153 : RationalBound (-16663256088829/100000000000000) (-8331628044411/50000000000000) z153 := by
    dsimp only [z153]
    exact rationalBound_neg hz152 (by norm_num) (by norm_num)
  let z154 : ℝ := z99+z153
  have hz154 : RationalBound (83336743911171/100000000000000) (41668371955589/50000000000000) z154 := by
    dsimp only [z154]
    exact rationalBound_add hz99 hz153 (by norm_num) (by norm_num)
  let z155 : ℝ := -z146
  have hz155 : RationalBound (5973213749463/1000000000000) (746651718683/125000000000) z155 := by
    dsimp only [z155]
    exact rationalBound_neg hz146 (by norm_num) (by norm_num)
  let z156 : ℝ := 1/z155
  have hz156 : RationalBound (3348281317037/20000000000000) (16741406585189/100000000000000) z156 := by
    dsimp only [z156]
    exact rationalBound_inv_pos hz155 (by norm_num) (by norm_num) (by norm_num)
  let z157 : ℝ := z154*z156
  have hz157 : RationalBound (13951743133023/100000000000000) (13951743133029/100000000000000) z157 := by
    dsimp only [z157]
    exact rationalBound_mul hz154 hz156
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z158 : ℝ := z113*z71
  have hz158 : RationalBound (-9/10) (-9/10) z158 := by
    dsimp only [z158]
    exact rationalBound_mul hz113 hz71
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z159 : ℝ := Real.exp z158
  have hz159 : RationalBound (40656965974059/100000000000000) (2032848298703/5000000000000) z159 := by
    dsimp only [z159]
    exact rationalBound_exp hz158 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z160 : ℝ := -z159
  have hz160 : RationalBound (-2032848298703/5000000000000) (-40656965974059/100000000000000) z160 := by
    dsimp only [z160]
    exact rationalBound_neg hz159 (by norm_num) (by norm_num)
  let z161 : ℝ := z99+z160
  have hz161 : RationalBound (2967151701297/5000000000000) (59343034025941/100000000000000) z161 := by
    dsimp only [z161]
    exact rationalBound_add hz99 hz160 (by norm_num) (by norm_num)
  let z162 : ℝ := -z113
  have hz162 : RationalBound 3 3 z162 := by
    dsimp only [z162]
    exact rationalBound_neg hz113 (by norm_num) (by norm_num)
  let z163 : ℝ := 1/z162
  have hz163 : RationalBound (33333333333333/100000000000000) (16666666666667/50000000000000) z163 := by
    dsimp only [z163]
    exact rationalBound_inv_pos hz162 (by norm_num) (by norm_num) (by norm_num)
  let z164 : ℝ := z161*z163
  have hz164 : RationalBound (19781011341979/100000000000000) (19781011341981/100000000000000) z164 := by
    dsimp only [z164]
    exact rationalBound_mul hz161 hz163
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z165 : ℝ := z121*z145
  have hz165 : RationalBound (33614757112833/50000000000000) (67229514230781/100000000000000) z165 := by
    dsimp only [z165]
    exact rationalBound_mul hz121 hz145
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z166 : ℝ := z165*z157
  have hz166 : RationalBound (1172461141793/12500000000000) (4689844567531/50000000000000) z166 := by
    dsimp only [z166]
    exact rationalBound_mul hz165 hz157
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z167 : ℝ := z145*z157
  have hz167 : RationalBound (33350005811/800000000000) (833750145339/20000000000000) z167 := by
    dsimp only [z167]
    exact rationalBound_mul hz145 hz157
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z168 : ℝ := z164*z164
  have hz168 : RationalBound (782576819423/20000000000000) (978221024279/25000000000000) z168 := by
    dsimp only [z168]
    exact rationalBound_mul hz164 hz164
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z169 : ℝ := -z168
  have hz169 : RationalBound (-978221024279/25000000000000) (-782576819423/20000000000000) z169 := by
    dsimp only [z169]
    exact rationalBound_neg hz168 (by norm_num) (by norm_num)
  let z170 : ℝ := z167+z169
  have hz170 : RationalBound (255866629259/100000000000000) (12793331479/5000000000000) z170 := by
    dsimp only [z170]
    exact rationalBound_add hz167 hz169 (by norm_num) (by norm_num)
  let z171 : ℝ := z95*z170
  have hz171 : RationalBound (10180139182499/20000000000000) (50900721120641/100000000000000) z171 := by
    dsimp only [z171]
    exact rationalBound_mul hz95 hz170
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z172 : ℝ := z166+z171
  have hz172 : RationalBound (60280385046839/100000000000000) (60280410255703/100000000000000) z172 := by
    dsimp only [z172]
    exact rationalBound_add hz166 hz171 (by norm_num) (by norm_num)
  let z173 : ℝ := z113*z71
  have hz173 : RationalBound (-9/10) (-9/10) z173 := by
    dsimp only [z173]
    exact rationalBound_mul hz113 hz71
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z174 : ℝ := Real.exp z173
  have hz174 : RationalBound (40656965974059/100000000000000) (2032848298703/5000000000000) z174 := by
    dsimp only [z174]
    exact rationalBound_exp hz173 (by norm_num) (by norm_num)
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
      (by norm_num [expTaylor18,expRemainder18,Finset.sum_range_succ,Nat.factorial])
  let z175 : ℝ := z99+z174
  have hz175 : RationalBound (140656965974059/100000000000000) (7032848298703/5000000000000) z175 := by
    dsimp only [z175]
    exact rationalBound_add hz99 hz174 (by norm_num) (by norm_num)
  let z176 : ℝ := z175*z175
  have hz176 : RationalBound (7913752830811/4000000000000) (197843820770279/100000000000000) z176 := by
    dsimp only [z176]
    exact rationalBound_mul hz175 hz175
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z177 : ℝ := z134*z172
  have hz177 : RationalBound (60280385046839/25000000000000) (60280410255703/25000000000000) z177 := by
    dsimp only [z177]
    exact rationalBound_mul hz134 hz172
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let z178 : ℝ := -z177
  have hz178 : RationalBound (-60280410255703/25000000000000) (-60280385046839/25000000000000) z178 := by
    dsimp only [z178]
    exact rationalBound_neg hz177 (by norm_num) (by norm_num)
  let z179 : ℝ := z176+z178
  have hz179 : RationalBound (-43277820252537/100000000000000) (-43277719417077/100000000000000) z179 := by
    dsimp only [z179]
    exact rationalBound_add hz176 hz178 (by norm_num) (by norm_num)
  have hVpos : 0 < z38 := by linarith [hz38.1]
  have hU : qsiActualSlowUpperSq (1/5) 1 (3*s) (3*q) (3*(q^2+1/4)/s)
      (qsiStationaryFieldVariance (1/5) (3*s) (3*q) (3*(q^2+1/4)/s)) (1/10) = z81 := by
    rw [qsiActualSlowUpperSq_eq hmu hlight hVpos.ne']
    norm_num only [show (2*(1:ℝ)+1)=3 by norm_num]
    dsimp only [slowUpperSq,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92,z93,z94,z95,z96,z97,z98,z99,z100,z101,z102,z103,z104,z105,z106,z107,z108,z109,z110,z111,z112,z113,z114,z115,z116,z117,z118,z119,z120,z121,z122,z123,z124,z125,z126,z127,z128,z129,z130,z131,z132,z133,z134,z135,z136,z137,z138,z139,z140,z141,z142,z143,z144,z145,z146,z147,z148,z149,z150,z151,z152,z153,z154,z155,z156,z157,z158,z159,z160,z161,z162,z163,z164,z165,z166,z167,z168,z169,z170,z171,z172,z173,z174,z175,z176,z177,z178,z179]
    ring_nf
  have hW1 : qsiEBWitness (1/5) (3*s) (3*q) (3*(q^2+1/4)/s) (1/10) = z137 := by
    unfold qsiEBWitness
    rw [qsiNoise_det_two_scalar hmu hlight]
    change (1+Real.exp (-3*(1/10)))^2 - 4*(Matrix.det (qsiBoundaryDiffusion s q)*
      qsiH (2*qsiLambdaSlow (1/5)) (1/10)*qsiH (2*qsiLambdaFast (1/5)) (1/10)+
      ((3*(q^2+1/4)/s+(1/5)^2*(3*s)+3*(3*q))^2/qsiGap (1/5)^2)*
      (qsiH (2*qsiLambdaSlow (1/5)) (1/10)*qsiH (2*qsiLambdaFast (1/5)) (1/10)-qsiH (-3) (1/10)^2)) = _
    rw [qsiBoundaryDiffusion_det hspos]
    simp only [qsiH_neg_form,pow_two]
    dsimp only [slowUpperSq,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92,z93,z94,z95,z96,z97,z98,z99,z100,z101,z102,z103,z104,z105,z106,z107,z108,z109,z110,z111,z112,z113,z114,z115,z116,z117,z118,z119,z120,z121,z122,z123,z124,z125,z126,z127,z128,z129,z130,z131,z132,z133,z134,z135,z136,z137,z138,z139,z140,z141,z142,z143,z144,z145,z146,z147,z148,z149,z150,z151,z152,z153,z154,z155,z156,z157,z158,z159,z160,z161,z162,z163,z164,z165,z166,z167,z168,z169,z170,z171,z172,z173,z174,z175,z176,z177,z178,z179]
    ring_nf
  have hW3 : qsiEBWitness (1/5) (3*s) (3*q) (3*(q^2+1/4)/s) (3/10) = z179 := by
    unfold qsiEBWitness
    rw [qsiNoise_det_two_scalar hmu hlight]
    change (1+Real.exp (-3*(3/10)))^2 - 4*(Matrix.det (qsiBoundaryDiffusion s q)*
      qsiH (2*qsiLambdaSlow (1/5)) (3/10)*qsiH (2*qsiLambdaFast (1/5)) (3/10)+
      ((3*(q^2+1/4)/s+(1/5)^2*(3*s)+3*(3*q))^2/qsiGap (1/5)^2)*
      (qsiH (2*qsiLambdaSlow (1/5)) (3/10)*qsiH (2*qsiLambdaFast (1/5)) (3/10)-qsiH (-3) (3/10)^2)) = _
    rw [qsiBoundaryDiffusion_det hspos]
    simp only [qsiH_neg_form,pow_two]
    dsimp only [slowUpperSq,z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92,z93,z94,z95,z96,z97,z98,z99,z100,z101,z102,z103,z104,z105,z106,z107,z108,z109,z110,z111,z112,z113,z114,z115,z116,z117,z118,z119,z120,z121,z122,z123,z124,z125,z126,z127,z128,z129,z130,z131,z132,z133,z134,z135,z136,z137,z138,z139,z140,z141,z142,z143,z144,z145,z146,z147,z148,z149,z150,z151,z152,z153,z154,z155,z156,z157,z158,z159,z160,z161,z162,z163,z164,z165,z166,z167,z168,z169,z170,z171,z172,z173,z174,z175,z176,z177,z178,z179]
    ring_nf
  refine ⟨hVpos, ?_, ?_, ?_, ?_, ?_⟩
  · have hbound : z65 ≤ z59 := by linarith [hz65.2,hz59.1]
    convert hbound using 1 <;> dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92,z93,z94,z95,z96,z97,z98,z99,z100,z101,z102,z103,z104,z105,z106,z107,z108,z109,z110,z111,z112,z113,z114,z115,z116,z117,z118,z119,z120,z121,z122,z123,z124,z125,z126,z127,z128,z129,z130,z131,z132,z133,z134,z135,z136,z137,z138,z139,z140,z141,z142,z143,z144,z145,z146,z147,z148,z149,z150,z151,z152,z153,z154,z155,z156,z157,z158,z159,z160,z161,z162,z163,z164,z165,z166,z167,z168,z169,z170,z171,z172,z173,z174,z175,z176,z177,z178,z179] <;> ring_nf
  · rw [hU]
    linarith [hz81.2]
  · rw [hW1]
    linarith [hz137.1]
  · rw [hW3]
    linarith [hz179.2]
  · have hbound : (7/5)*(1/1000000) ≤ z86 := by linarith [hz86.1]
    convert hbound using 1 <;> dsimp only [z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30,z31,z32,z33,z34,z35,z36,z37,z38,z39,z40,z41,z42,z43,z44,z45,z46,z47,z48,z49,z50,z51,z52,z53,z54,z55,z56,z57,z58,z59,z60,z61,z62,z63,z64,z65,z66,z67,z68,z69,z70,z71,z72,z73,z74,z75,z76,z77,z78,z79,z80,z81,z82,z83,z84,z85,z86,z87,z88,z89,z90,z91,z92,z93,z94,z95,z96,z97,z98,z99,z100,z101,z102,z103,z104,z105,z106,z107,z108,z109,z110,z111,z112,z113,z114,z115,z116,z117,z118,z119,z120,z121,z122,z123,z124,z125,z126,z127,z128,z129,z130,z131,z132,z133,z134,z135,z136,z137,z138,z139,z140,z141,z142,z143,z144,z145,z146,z147,z148,z149,z150,z151,z152,z153,z154,z155,z156,z157,z158,z159,z160,z161,z162,z163,z164,z165,z166,z167,z168,z169,z170,z171,z172,z173,z174,z175,z176,z177,z178,z179] <;> ring_nf

end Mukanov


namespace Mukanov
open scoped MatrixOrder Matrix.Norms.L2Operator

abbrev BuresJointIndex := Quad ⊕ Quad

/-- All four original joint coordinates are retained in the Gram factor. -/
def buresWedge (U : Matrix Quad BuresJointIndex ℝ) (p : BuresJointIndex × BuresJointIndex) : ℝ :=
  U 0 p.1*U 1 p.2-U 0 p.2*U 1 p.1

/-- Finite Cauchy--Binet in the source two-coordinate case. -/
lemma bures_wedge_cross (U V : Matrix Quad BuresJointIndex ℝ) :
    (∑ p, buresWedge U p*buresWedge V p) = 2*Matrix.det (U*Matrix.transpose V) := by
  simp [buresWedge,Matrix.det_fin_two,Matrix.mul_apply,Matrix.transpose_apply,
    Fintype.sum_prod_type,Fintype.sum_sum_type,Fin.sum_univ_two]
  ring

lemma bures_wedge_sq (U : Matrix Quad BuresJointIndex ℝ) :
    (∑ p, buresWedge U p^2) = 2*Matrix.det (U*Matrix.transpose U) := by
  simpa only [pow_two] using bures_wedge_cross U U

/-- Determinant Cauchy--Schwarz is valid for singular Gram matrices. -/
lemma bures_gram_det_bound (U V : Matrix Quad BuresJointIndex ℝ) :
    Matrix.det (U*Matrix.transpose V)^2 ≤
      Matrix.det (U*Matrix.transpose U)*Matrix.det (V*Matrix.transpose V) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (buresWedge U) (buresWedge V)
  simp only [bures_wedge_cross,bures_wedge_sq] at h
  nlinarith

def buresSkewPair (U V : Matrix Quad BuresJointIndex ℝ)
    (p : BuresJointIndex × BuresJointIndex) : ℝ :=
  (U 0 p.1*V 0 p.2+U 1 p.1*V 1 p.2)-(U 0 p.2*V 0 p.1+U 1 p.2*V 1 p.1)

/-- Trace positivity as a finite sum of squares, with no inverse matrix. -/
lemma bures_skew_trace_identity (U V : Matrix Quad BuresJointIndex ℝ) :
    (∑ p, buresSkewPair U V p^2) =
      2*(Matrix.trace ((U*Matrix.transpose U)*(V*Matrix.transpose V))-
        Matrix.trace ((U*Matrix.transpose V)*(U*Matrix.transpose V))) := by
  simp [buresSkewPair,Matrix.trace,Matrix.mul_apply,Matrix.transpose_apply,
    Fintype.sum_prod_type,Fintype.sum_sum_type,Fin.sum_univ_two]
  ring

lemma bures_trace_square_identity (K : Mat2) :
    Matrix.trace K^2 = Matrix.trace (K*K)+2*Matrix.det K := by
  simp [Matrix.trace,Matrix.mul_apply,Matrix.det_fin_two,Fin.sum_univ_two]
  ring

lemma bures_gram_trace_bound (U V : Matrix Quad BuresJointIndex ℝ) :
    Matrix.trace (U*Matrix.transpose V)^2 ≤
      Matrix.trace ((U*Matrix.transpose U)*(V*Matrix.transpose V))+
        2*Matrix.det (U*Matrix.transpose V) := by
  have h : 0 ≤ ∑ p, buresSkewPair U V p^2 :=
    Finset.sum_nonneg (fun p _ => sq_nonneg _)
  rw [bures_skew_trace_identity] at h
  rw [bures_trace_square_identity]
  linarith

lemma matrix_select_gram {κ ι : Type*} [Fintype κ]
    (A : Matrix κ κ ℝ) (left right : ι → κ) :
    (A*Matrix.transpose A).submatrix left right =
      A.submatrix left id * Matrix.transpose (A.submatrix right id) := by
  ext i j
  simp [Matrix.mul_apply,Matrix.submatrix_apply,Matrix.transpose_apply]

/-- Every feasible block covariance has actual finite Gram factors. This
uses the PSD square root, not a positive-definiteness assumption. -/
theorem bures_block_gram_factor {C D K : Mat2} (h : GaussianBlockFeasible C D K) :
    ∃ U V : Matrix Quad BuresJointIndex ℝ,
      U*Matrix.transpose U=C ∧ V*Matrix.transpose V=D ∧ U*Matrix.transpose V=K := by
  let G : Matrix BuresJointIndex BuresJointIndex ℝ := Matrix.fromBlocks C K (Matrix.transpose K) D
  let A := CFC.sqrt G
  have hG : G.PosSemidef := h
  have hA : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)
  have hs : Matrix.transpose A=A := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hg : A*Matrix.transpose A=G := by
    rw [hs]
    exact CFC.sqrt_mul_sqrt_self G hG.nonneg
  refine ⟨A.submatrix Sum.inl id,A.submatrix Sum.inr id,?_,?_,?_⟩
  · rw [← matrix_select_gram,hg]
    rfl
  · rw [← matrix_select_gram,hg]
    rfl
  · rw [← matrix_select_gram,hg]
    rfl

noncomputable def buresFidelity2 (C D : Mat2) : ℝ :=
  Real.sqrt (Matrix.trace (C*D)+2*Real.sqrt (Matrix.det C*Matrix.det D))

/-- Upper value of the source 2x2 covariance optimization. Its proof covers
all singular PSD blocks, with no epsilon perturbation of marginal measures. -/
theorem bures_cross_trace_le {C D K : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef)
    (h : GaussianBlockFeasible C D K) : Matrix.trace K ≤ buresFidelity2 C D := by
  obtain ⟨U,V,hU,hV,hK⟩ := bures_block_gram_factor h
  have hd := bures_gram_det_bound U V
  have ht := bures_gram_trace_bound U V
  rw [hU,hV,hK] at hd ht
  have hdn := mul_nonneg hC.det_nonneg hD.det_nonneg
  have hds := Real.sq_sqrt hdn
  have hdk : Matrix.det K ≤ Real.sqrt (Matrix.det C*Matrix.det D) := by
    nlinarith [Real.sqrt_nonneg (Matrix.det C*Matrix.det D)]
  have hu : Matrix.trace K^2 ≤ Matrix.trace (C*D)+2*Real.sqrt (Matrix.det C*Matrix.det D) := by
    linarith
  have hn : 0 ≤ Matrix.trace (C*D)+2*Real.sqrt (Matrix.det C*Matrix.det D) :=
    (sq_nonneg (Matrix.trace K)).trans hu
  have hs := Real.sq_sqrt hn
  unfold buresFidelity2
  nlinarith [Real.sqrt_nonneg (Matrix.trace (C*D)+2*Real.sqrt (Matrix.det C*Matrix.det D))]

/-- Generic row-stacked Gram matrices give feasible Gaussian covariances. -/
lemma gaussianBlockFeasible_gram {κ : Type*} [Fintype κ]
    (A B : Matrix Quad κ ℝ) :
    GaussianBlockFeasible (A*Matrix.transpose A) (B*Matrix.transpose B) (A*Matrix.transpose B) := by
  have h := Matrix.posSemidef_self_mul_conjTranspose (Matrix.fromRows A B)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_fromRows,
    Matrix.fromRows_mul_fromCols,Matrix.transpose_mul,Matrix.transpose_transpose,GaussianBlockFeasible] using h

end Mukanov

namespace Mukanov
open scoped MatrixOrder Matrix.Norms.L2Operator

/-- Trace of the positive square root of a 2x2 PSD matrix. -/
theorem bures_sqrt_trace_two {H : Mat2} (hH : H.PosSemidef) :
    Matrix.trace (CFC.sqrt H) = Real.sqrt (Matrix.trace H+2*Real.sqrt (Matrix.det H)) := by
  let R := CFC.sqrt H
  have hR : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)
  have hRR : R*R=H := CFC.sqrt_mul_sqrt_self H hH.nonneg
  have hd : Matrix.det H=Matrix.det R^2 := by
    rw [← hRR,Matrix.det_mul,pow_two]
  have hdr : Real.sqrt (Matrix.det H)=Matrix.det R := by
    rw [hd,Real.sqrt_sq hR.det_nonneg]
  have ht := bures_trace_square_identity R
  rw [hRR] at ht
  change Matrix.trace R = _
  rw [hdr,← ht,Real.sqrt_sq hR.trace_nonneg]

/-- The square root is applied to the symmetric PSD sandwich, never to CD. -/
theorem bures_fidelity_trace_sqrt {C D : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    buresFidelity2 C D = Matrix.trace (CFC.sqrt (CFC.sqrt D*C*CFC.sqrt D)) := by
  let B := CFC.sqrt D
  have hB : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)
  have hBB : B*B=D := CFC.sqrt_mul_sqrt_self D hD.nonneg
  have hBt : Matrix.transpose B=B := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.isHermitian.eq
  have hH : (B*C*B).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,hBt] using
      hC.mul_mul_conjTranspose_same B
  have ht : Matrix.trace (B*C*B)=Matrix.trace (C*D) := by
    rw [Matrix.trace_mul_cycle,hBB,Matrix.trace_mul_comm]
  have hd : Matrix.det (B*C*B)=Matrix.det C*Matrix.det D := by
    rw [← hBB,Matrix.det_mul,Matrix.det_mul,Matrix.det_mul]
    ring
  rw [bures_sqrt_trace_two hH,ht,hd]
  rfl

lemma bures_polar_scalar_identity {A B : Mat2} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    Matrix.trace (B*A)^2 + ((B*A) 0 1-(B*A) 1 0)^2 =
      Matrix.trace ((A*A)*(B*B))+2*Matrix.det A*Matrix.det B := by
  have ha := (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).apply 0 1
  have hb := (Matrix.isHermitian_iff_isSymm.mp hB.isHermitian).apply 0 1
  simp [Matrix.trace,Matrix.mul_apply,Matrix.det_fin_two,Fin.sum_univ_two,ha,hb]
  ring

noncomputable def buresRotation (x y t : ℝ) : Mat2 := Mat2.ofEntries (x/t) (-y/t) (y/t) (x/t)

lemma buresRotation_orthogonal {x y t : ℝ} (ht : t ≠ 0) (hs : t^2=x^2+y^2) :
    Matrix.transpose (buresRotation x y t)*buresRotation x y t=1 ∧
      buresRotation x y t*Matrix.transpose (buresRotation x y t)=1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [buresRotation,Mat2.ofEntries,Matrix.mul_apply,Matrix.transpose_apply,
      Matrix.vecMul,dotProduct,Fin.sum_univ_two] <;> field_simp [ht] <;> nlinarith [hs]

lemma buresRotation_trace (M : Mat2) {t : ℝ} (ht : t ≠ 0)
    (hs : t^2=Matrix.trace M^2+(M 0 1-M 1 0)^2) :
    Matrix.trace (M*buresRotation (Matrix.trace M) (M 0 1-M 1 0) t)=t := by
  simp [Matrix.trace,Fin.sum_univ_two] at hs
  simp [buresRotation,Mat2.ofEntries,Matrix.trace,Matrix.mul_apply,Matrix.vecMul,
    dotProduct,Fin.sum_univ_two]
  field_simp [ht]
  nlinarith [hs]

/-- An optimal cross covariance is attained even when C or D is singular.
A two-dimensional polar rotation supplies it without regularizing the laws. -/
theorem bures_cross_trace_attained {C D : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    ∃ K : Mat2, GaussianBlockFeasible C D K ∧ Matrix.trace K=buresFidelity2 C D := by
  let A := CFC.sqrt C
  let B := CFC.sqrt D
  have hA : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)
  have hB : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)
  have hAA : A*A=C := CFC.sqrt_mul_sqrt_self C hC.nonneg
  have hBB : B*B=D := CFC.sqrt_mul_sqrt_self D hD.nonneg
  have hAt : Matrix.transpose A=A := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hBt : Matrix.transpose B=B := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.isHermitian.eq
  have hdC : Matrix.det C=Matrix.det A^2 := by rw [← hAA,Matrix.det_mul,pow_two]
  have hdD : Matrix.det D=Matrix.det B^2 := by rw [← hBB,Matrix.det_mul,pow_two]
  have hd : Real.sqrt (Matrix.det C*Matrix.det D)=Matrix.det A*Matrix.det B := by
    rw [hdC,hdD,← mul_pow,Real.sqrt_sq (mul_nonneg hA.det_nonneg hB.det_nonneg)]
  let x := Matrix.trace (B*A)
  let y := (B*A) 0 1-(B*A) 1 0
  let t := Real.sqrt (x^2+y^2)
  have hts : t^2=x^2+y^2 := Real.sq_sqrt (by positivity)
  have hscalar : x^2+y^2=Matrix.trace (C*D)+2*Real.sqrt (Matrix.det C*Matrix.det D) := by
    have h := bures_polar_scalar_identity hA hB
    rw [hAA,hBB] at h
    rw [hd]
    simpa only [mul_assoc] using h
  have htf : t=buresFidelity2 C D := by
    change Real.sqrt (x^2+y^2)=_
    rw [hscalar]
    rfl
  have hTop : A*Matrix.transpose A=C := by rw [hAt,hAA]
  have hBottom : B*Matrix.transpose B=D := by rw [hBt,hBB]
  by_cases ht : t=0
  · have hx : x=0 := by rw [ht] at hts; nlinarith [sq_nonneg y]
    refine ⟨A*Matrix.transpose B,?_,?_⟩
    · simpa only [hTop,hBottom] using gaussianBlockFeasible_gram A B
    · rw [hBt,Matrix.trace_mul_comm]
      change x=buresFidelity2 C D
      rw [hx,← htf,ht]
  · let R := buresRotation x y t
    have hR : Matrix.transpose R*R=1 := (buresRotation_orthogonal ht hts).1
    let V := B*Matrix.transpose R
    have hV : V*Matrix.transpose V=D := by
      dsimp [V]
      rw [Matrix.transpose_mul,Matrix.transpose_transpose]
      calc
        B*Matrix.transpose R*(R*Matrix.transpose B) =
          B*(Matrix.transpose R*R)*Matrix.transpose B := by simp only [Matrix.mul_assoc]
        _ = D := by rw [hR,Matrix.mul_one,hBottom]
    have hCross : A*Matrix.transpose V=A*R*Matrix.transpose B := by
      dsimp [V]
      rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
    refine ⟨A*R*Matrix.transpose B,?_,?_⟩
    · have h := gaussianBlockFeasible_gram A V
      rwa [hTop,hV,hCross] at h
    · calc
        Matrix.trace (A*R*Matrix.transpose B)=Matrix.trace ((B*A)*R) := by
          rw [hBt,Matrix.trace_mul_comm (A*R) B,Matrix.mul_assoc]
        _ = t := buresRotation_trace (B*A) ht hts
        _ = buresFidelity2 C D := htf

end Mukanov

namespace Mukanov
open Set
open scoped MatrixOrder Matrix.Norms.L2Operator

/-- The finite covariance optimization has exactly the source Bures value,
with the supremum attained for singular as well as nonsingular inputs. -/
theorem bures_cross_trace_supremum {C D : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    sSup {z : ℝ | ∃ K : Mat2, GaussianBlockFeasible C D K ∧ z=Matrix.trace K} =
      buresFidelity2 C D := by
  obtain ⟨K,hK,hv⟩ := bures_cross_trace_attained hC hD
  have hb : BddAbove {z : ℝ | ∃ K : Mat2, GaussianBlockFeasible C D K ∧ z=Matrix.trace K} := by
    refine ⟨buresFidelity2 C D,?_⟩
    rintro z ⟨L,hL,rfl⟩
    exact bures_cross_trace_le hC hD hL
  apply le_antisymm
  · have hne : {z : ℝ | ∃ L : Mat2, GaussianBlockFeasible C D L ∧ z=Matrix.trace L}.Nonempty :=
      ⟨Matrix.trace K,K,hK,rfl⟩
    apply csSup_le hne
    rintro z ⟨L,hL,rfl⟩
    exact bures_cross_trace_le hC hD hL
  · exact le_csSup hb ⟨K,hK,hv.symm⟩

end Mukanov


namespace Mukanov
open MeasureTheory ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.L2Operator

/-- The difference covariance of a feasible joint block is positive. -/
theorem gaussianBlock_difference_posSemidef {C D K : Mat2} (h : GaussianBlockFeasible C D K) :
    (C+D-K-Matrix.transpose K).PosSemidef := by
  let M : Matrix Quad (Quad ⊕ Quad) ℝ := Matrix.fromCols 1 (-1)
  have hp := h.mul_mul_conjTranspose_same M
  have he : M*Matrix.fromBlocks C K (Matrix.transpose K) D*Matrix.transpose M =
      C+D-K-Matrix.transpose K := by
    simp [M,Matrix.transpose_fromCols,Matrix.fromCols_mul_fromBlocks,
      Matrix.fromCols_mul_fromRows,Matrix.transpose_neg,Matrix.transpose_one]
    abel
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,he] using hp

theorem gaussianBlock_cost_nonneg {C D K : Mat2} (h : GaussianBlockFeasible C D K)
    (m n : EuclideanSpace ℝ Quad) :
    0 ≤ ‖m-n‖^2+Matrix.trace C+Matrix.trace D-2*Matrix.trace K := by
  have ht := (gaussianBlock_difference_posSemidef h).trace_nonneg
  simp only [Matrix.trace_sub,Matrix.trace_add,Matrix.trace_transpose] at ht
  nlinarith [sq_nonneg ‖m-n‖]

/-- Exact Bures--Wasserstein value for every 2x2 PSD Gaussian marginal,
including zero-rank and rank-one covariance. The infimum is over all couplings. -/
theorem gaussian_bures_two_ennreal (m n : EuclideanSpace ℝ Quad)
    {C D : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    wasserstein2Sq (multivariateGaussian m C) (multivariateGaussian n D) =
      ENNReal.ofReal (‖m-n‖^2+Matrix.trace C+Matrix.trace D-2*buresFidelity2 C D) := by
  apply le_antisymm
  · obtain ⟨K,hK,htrace⟩ := bures_cross_trace_attained hC hD
    have h := wasserstein2Sq_le_cost (gaussianBlockCoupling m n C D K hK)
    rwa [gaussianCoupling_cost_crossCovariance hC hD,gaussianBlockCoupling_crossCovariance,htrace] at h
  · apply le_iInf
    intro c
    rw [gaussianCoupling_cost_crossCovariance hC hD]
    apply ENNReal.ofReal_le_ofReal
    have h := bures_cross_trace_le hC hD (couplingCrossCovariance_feasible hC hD c)
    linarith

theorem gaussian_bures_two_scalar (m n : EuclideanSpace ℝ Quad)
    {C D : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    (wasserstein2Sq (multivariateGaussian m C) (multivariateGaussian n D)).toReal =
      ‖m-n‖^2+Matrix.trace C+Matrix.trace D-
        2*Real.sqrt (Matrix.trace (C*D)+2*Real.sqrt (Matrix.det C*Matrix.det D)) := by
  have hn : 0 ≤ ‖m-n‖^2+Matrix.trace C+Matrix.trace D-2*buresFidelity2 C D := by
    obtain ⟨K,hK,htrace⟩ := bures_cross_trace_attained hC hD
    have h := gaussianBlock_cost_nonneg hK m n
    rwa [htrace] at h
  rw [gaussian_bures_two_ennreal m n hC hD,ENNReal.toReal_ofReal hn]
  rfl

/-- The original symmetric PSD sandwich Bures formula, derived from the
genuine transport infimum rather than installed as its definition. -/
theorem gaussian_bures_two (m n : EuclideanSpace ℝ Quad)
    {C D : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    (wasserstein2Sq (multivariateGaussian m C) (multivariateGaussian n D)).toReal =
      ‖m-n‖^2+Matrix.trace
        (C+D-(2:ℝ) • CFC.sqrt (CFC.sqrt D*C*CFC.sqrt D)) := by
  rw [gaussian_bures_two_scalar m n hC hD]
  have h := bures_fidelity_trace_sqrt hC hD
  unfold buresFidelity2 at h
  rw [h]
  simp only [Matrix.trace_sub,Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
  ring

/-- The optimum is attained by a genuine Gaussian probability coupling.
Neither existence nor Gaussian optimality is an assumption. -/
theorem gaussian_bures_two_optimal_coupling (m n : EuclideanSpace ℝ Quad)
    {C D : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    ∃ c : ProbabilityCoupling (multivariateGaussian m C) (multivariateGaussian n D),
      IsGaussian c.joint ∧ quadraticCouplingCost c =
        wasserstein2Sq (multivariateGaussian m C) (multivariateGaussian n D) := by
  obtain ⟨K,hK,htrace⟩ := bures_cross_trace_attained hC hD
  refine ⟨gaussianBlockCoupling m n C D K hK,inferInstance,?_⟩
  rw [gaussianCoupling_cost_crossCovariance hC hD,gaussianBlockCoupling_crossCovariance,
    htrace,gaussian_bures_two_ennreal m n hC hD]

end Mukanov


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


namespace Mukanov
open scoped ComplexOrder Matrix.Norms.L2Operator

/-- The source uncertainty condition implies a real positive covariance. -/
theorem quantumCovariance_real_posSemidef {C : Mat2} (hC : IsQuantumCovariance C) :
    C.PosSemidef := by
  have hU : (covarianceUncertaintyMatrix C).PosSemidef := hC
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rw [Matrix.IsHermitian.ext_iff]
    intro i j
    have h := congrArg Complex.re (hU.isHermitian.apply i j)
    fin_cases i <;> fin_cases j <;>
      simpa [covarianceUncertaintyMatrix, complexify2, Mat2.omega, Mat2.ofEntries] using h
  · intro x
    have h := hU.dotProduct_mulVec_nonneg (fun i => (x i : ℂ))
    have hr := (Complex.nonneg_iff.mp h).1
    simpa [covarianceUncertaintyMatrix, complexify2, Mat2.omega, Mat2.ofEntries,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hr

/-- Quadratic variance in a real input direction. -/
noncomputable def rowCovariance (r : Quad → ℝ) (C : Mat2) : ℝ :=
  ∑ i, ∑ j, r i * C i j * r j

lemma real_covariance_trace_complement {C : Mat2} (hC : C.PosSemidef) :
    (Matrix.trace C • (1 : Mat2) - C).PosSemidef := by
  have h := hC.mul_mul_conjTranspose_same Mat2.omega
  have hs := (Matrix.isHermitian_iff_isSymm.mp hC.isHermitian).apply 0 1
  have he : Mat2.omega * C * Mat2.omega.conjTranspose = Matrix.trace C • (1 : Mat2) - C := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Mat2.omega, Mat2.ofEntries, Matrix.mul_apply, Matrix.trace,
        Matrix.conjTranspose_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hs] <;> ring
  rwa [he] at h

lemma rowCovariance_le_trace {C : Mat2} (hC : C.PosSemidef) (r : Quad → ℝ) :
    rowCovariance r C ≤ Matrix.trace C *
      ‖(WithLp.toLp 2 r : EuclideanSpace ℝ Quad)‖^2 := by
  have h := (real_covariance_trace_complement hC).dotProduct_mulVec_nonneg r
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.trace] at h
  simp [rowCovariance, Matrix.trace, PiLp.norm_sq_eq_of_L2,
    Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
  nlinarith

lemma row_input_energy_bound {n : ℝ} {C : Mat2}
    {d : EuclideanSpace ℝ Quad} (h : QSIInputAdmissible n d C) (r : Quad → ℝ) :
    (∑ i, r i * d i)^2 + rowCovariance r C ≤
      (2*n+1) * ‖(WithLp.toLp 2 r : EuclideanSpace ℝ Quad)‖^2 := by
  let v : EuclideanSpace ℝ Quad := WithLp.toLp 2 r
  have hc := rowCovariance_le_trace (quantumCovariance_real_posSemidef h.1) r
  have he : (∑ i, r i * d i) = inner ℝ v d := by
    simp [v, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_two, mul_comm]
  rw [he]
  have hi := abs_real_inner_le_norm v d
  have hsq := mul_self_le_mul_self (abs_nonneg (inner ℝ v d)) hi
  simp only [← pow_two, sq_abs, mul_pow] at hsq
  have he := mul_le_mul_of_nonneg_right h.2 (sq_nonneg ‖v‖)
  dsimp [v] at hsq he ⊢
  nlinarith

end Mukanov


namespace Mukanov
open MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-- Exact and slow field-noise rows in the same lag variable. -/
noncomputable def qsiOneTimeKernel (mu s : ℝ) : Mat2 :=
  Mat2.ofEntries
    (Real.sqrt mu * qsiXMatrix mu s 0 0)
    (Real.sqrt mu * qsiXMatrix mu s 0 1)
    (Real.sqrt mu * Real.exp (s*qsiLambdaSlow mu) * qsiEigenPInv mu 0 0)
    (Real.sqrt mu * Real.exp (s*qsiLambdaSlow mu) * qsiEigenPInv mu 0 1)

/-- Both input responses act on the same Hamiltonian-normalized input. -/
noncomputable def qsiOneTimeResponse (mu t : ℝ) : Mat2 :=
  fun p j => if p = 0 then qsiExactResponseRow mu t j else qsiSlowResponseRow mu t j

noncomputable def qsiOneTimeMean (mu t : ℝ) (d : EuclideanSpace ℝ Quad) :
    EuclideanSpace ℝ Quad :=
  WithLp.toLp 2 ![qsiExactFieldMean mu t d, qsiSlowFieldMean mu t d]

noncomputable def qsiOneTimeCovariance (mu t : ℝ) (C D : Mat2) : Mat2 :=
  finiteJointCovariance (qsiOneTimeResponse mu t) C D (qsiOneTimeKernel mu) t

noncomputable def qsiOneTimeJointLaw (mu t : ℝ) (d : EuclideanSpace ℝ Quad) (C D : Mat2) :
    Measure (EuclideanSpace ℝ Quad) :=
  multivariateGaussian (qsiOneTimeMean mu t d) (qsiOneTimeCovariance mu t C D)

lemma qsiOneTimeKernel_continuous (mu : ℝ) : Continuous (qsiOneTimeKernel mu) := by
  have hx := qsiXMatrix_continuous mu
  unfold qsiOneTimeKernel Mat2.ofEntries
  fun_prop

lemma qsiOneTimeNoiseKernel_continuous (mu : ℝ) (D : Mat2) :
    Continuous (fun s => qsiOneTimeKernel mu s * D * (qsiOneTimeKernel mu s).transpose) := by
  have h := qsiOneTimeKernel_continuous mu
  exact (h.mul continuous_const).mul h.matrix_transpose

theorem qsiOneTimeCovariance_posSemidef (mu : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {C D : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    (qsiOneTimeCovariance mu t C D).PosSemidef :=
  finiteJointCovariance_posSemidef _ hC hD _ ht

/-- Difference variance is a linear functional of the complete joint covariance. -/
def covarianceDifferenceCLM : Mat2 →L[ℝ] ℝ where
  toFun C := C 0 0 + C 1 1 - C 0 1 - C 1 0
  map_add' A B := by simp; ring
  map_smul' r A := by simp; ring
  cont := by fun_prop

/-- The joint Gram covariance retains precisely the synchronous error kernel. -/
lemma covarianceDifference_congruence (R D : Mat2) :
    covarianceDifferenceCLM (R * D * R.transpose) =
      ∑ i, ∑ j, (R 0 i-R 1 i) * D i j * (R 0 j-R 1 j) := by
  simp [covarianceDifferenceCLM, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two, Mat2.transpose]
  ring

lemma qsiOneTimeKernel_difference (mu s : ℝ) (j : Quad) :
    qsiOneTimeKernel mu s 0 j - qsiOneTimeKernel mu s 1 j =
      qsiNoiseDifferenceRow mu s j := by
  fin_cases j <;> simp [qsiOneTimeKernel, qsiNoiseDifferenceRow, Mat2.ofEntries] <;> ring

/-- A genuine joint Gaussian covariance has the already derived slow-noise
error as its synchronous difference variance. This is not a free cost premise. -/
theorem qsiOneTimeNoise_difference (mu a b c t : ℝ) :
    covarianceDifferenceCLM
      (finiteNoiseGram (qsiDiffusionMatrix a b c) (qsiOneTimeKernel mu) t) =
      qsiSynchronousNoiseError mu a b c t := by
  have hc := qsiOneTimeNoiseKernel_continuous mu (qsiDiffusionMatrix a b c)
  have he := covarianceDifferenceCLM.intervalIntegral_comp_comm
    (μ := volume) (hc.intervalIntegrable 0 t)
  have he2 : covarianceDifferenceCLM
      (finiteNoiseGram (qsiDiffusionMatrix a b c) (qsiOneTimeKernel mu) t) =
      ∫ s in (0:ℝ)..t, covarianceDifferenceCLM
        (qsiOneTimeKernel mu s * qsiDiffusionMatrix a b c * (qsiOneTimeKernel mu s).transpose) := by
    simpa only [finiteNoiseGram, Mat2.transpose] using he.symm
  rw [he2]
  unfold qsiSynchronousNoiseError
  apply intervalIntegral.integral_congr
  intro s _
  simpa only [qsiOneTimeKernel_difference, Mat2.transpose] using
    covarianceDifference_congruence (qsiOneTimeKernel mu s) (qsiDiffusionMatrix a b c)

/-- The diagonal exact noise is the source quantity mu*Y_QQ, including the
same mu factor as the prescribed stationary normalization. -/
theorem qsiOneTimeNoise_exact_variance (mu t : ℝ) (D : Mat2) (hmu : 0 ≤ mu) :
    finiteNoiseGram D (qsiOneTimeKernel mu) t 0 0 = mu * qsiNoise mu t D 0 0 := by
  have he := matrix2_integral_entry _ (qsiOneTimeNoiseKernel_continuous mu D) 0 t 0 0
  have he2 : finiteNoiseGram D (qsiOneTimeKernel mu) t 0 0 =
      ∫ s in (0:ℝ)..t, (qsiOneTimeKernel mu s * D * (qsiOneTimeKernel mu s).transpose) 0 0 := by
    simpa only [finiteNoiseGram, Mat2.transpose] using he
  rw [he2]
  unfold qsiNoise
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  have hr := Real.sq_sqrt hmu
  calc
    _ = Real.sqrt mu ^ 2 * (qsiXMatrix mu s * D * (qsiXMatrix mu s).transpose) 0 0 := by
      simp [qsiOneTimeKernel, Mat2.ofEntries, Matrix.mul_apply, Matrix.transpose_apply,
        Mat2.transpose, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      ring
    _ = _ := by rw [hr]


end Mukanov

namespace Mukanov
open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

/-- The exact field marginal of the constructed one-time joint Gaussian. -/
noncomputable def qsiExactFieldLaw (mu t : ℝ) (d : EuclideanSpace ℝ Quad) (C D : Mat2) :
    Measure ℝ := gaussianReal (qsiExactFieldMean mu t d)
      (qsiOneTimeCovariance mu t C D 0 0).toNNReal

/-- The slow field marginal of the same joint Gaussian, not a separately
sampled or independent-noise model. -/
noncomputable def qsiSlowFieldLaw (mu t : ℝ) (d : EuclideanSpace ℝ Quad) (C D : Mat2) :
    Measure ℝ := gaussianReal (qsiSlowFieldMean mu t d)
      (qsiOneTimeCovariance mu t C D 1 1).toNNReal

theorem qsiOneTimeJointLaw_exact_marginal (mu : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (d : EuclideanSpace ℝ Quad) {C D : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    Measure.map (fun x : EuclideanSpace ℝ Quad => x 0) (qsiOneTimeJointLaw mu t d C D) =
      qsiExactFieldLaw mu t d C D := by
  exact (measurePreserving_eval_multivariateGaussian
    (qsiOneTimeCovariance_posSemidef mu ht hC hD) (i := 0)).map_eq

theorem qsiOneTimeJointLaw_slow_marginal (mu : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (d : EuclideanSpace ℝ Quad) {C D : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    Measure.map (fun x : EuclideanSpace ℝ Quad => x 1) (qsiOneTimeJointLaw mu t d C D) =
      qsiSlowFieldLaw mu t d C D := by
  exact (measurePreserving_eval_multivariateGaussian
    (qsiOneTimeCovariance_posSemidef mu ht hC hD) (i := 1)).map_eq

lemma qsiOneTimeCovariance_difference (mu a b c t : ℝ) (C : Mat2) :
    covarianceDifferenceCLM (qsiOneTimeCovariance mu t C (qsiDiffusionMatrix a b c)) =
      rowCovariance (fun i => qsiExactResponseRow mu t i - qsiSlowResponseRow mu t i) C +
      qsiSynchronousNoiseError mu a b c t := by
  unfold qsiOneTimeCovariance finiteJointCovariance
  rw [map_add, qsiOneTimeNoise_difference]
  congr 1
  simpa [rowCovariance, qsiOneTimeResponse, Mat2.transpose] using
    covarianceDifference_congruence (qsiOneTimeResponse mu t) C

lemma qsi_response_mean_difference_sum (mu t : ℝ) (d : EuclideanSpace ℝ Quad) :
    qsiExactFieldMean mu t d - qsiSlowFieldMean mu t d =
      ∑ i, (qsiExactResponseRow mu t i - qsiSlowResponseRow mu t i) * d i := by
  simp [qsiExactFieldMean, qsiSlowFieldMean, Fin.sum_univ_two]
  ring

/-- Source-faithful one-time transport certificate: actual Gaussian laws,
a proved PSD joint covariance, a genuine coupling, and the input energy set. -/
theorem qsi_one_time_transport_upper
    (mu a b c : ℝ) {n t : ℝ} (ht : 0 ≤ t)
    {d : EuclideanSpace ℝ Quad} {C : Mat2} (hin : QSIInputAdmissible n d C)
    (hD : (qsiDiffusionMatrix a b c).PosSemidef) :
    (wasserstein2Sq
      (qsiExactFieldLaw mu t d C (qsiDiffusionMatrix a b c))
      (qsiSlowFieldLaw mu t d C (qsiDiffusionMatrix a b c))).toReal ≤
      (2*n+1) * ‖(WithLp.toLp 2 (qsiExactResponseRow mu t - qsiSlowResponseRow mu t) :
        EuclideanSpace ℝ Quad)‖^2 + qsiSynchronousNoiseError mu a b c t := by
  have hC := quantumCovariance_real_posSemidef hin.1
  have hcov := qsiOneTimeCovariance_posSemidef mu ht hC hD
  have h := gaussian_marginals_transport_upper (qsiOneTimeMean mu t d) hcov 0 1
  have hsym := (Matrix.isHermitian_iff_isSymm.mp hcov.isHermitian).apply 0 1
  have hdiff := qsiOneTimeCovariance_difference mu a b c t C
  change qsiOneTimeCovariance mu t C (qsiDiffusionMatrix a b c) 0 0 +
    qsiOneTimeCovariance mu t C (qsiDiffusionMatrix a b c) 1 1 -
    qsiOneTimeCovariance mu t C (qsiDiffusionMatrix a b c) 0 1 -
    qsiOneTimeCovariance mu t C (qsiDiffusionMatrix a b c) 1 0 = _ at hdiff
  rw [hsym] at hdiff
  have henergy := row_input_energy_bound hin
    (fun i => qsiExactResponseRow mu t i-qsiSlowResponseRow mu t i)
  rw [← qsi_response_mean_difference_sum] at henergy
  change (wasserstein2Sq
      (qsiExactFieldLaw mu t d C (qsiDiffusionMatrix a b c))
      (qsiSlowFieldLaw mu t d C (qsiDiffusionMatrix a b c))).toReal ≤ _ at h
  change (qsiExactFieldMean mu t d-qsiSlowFieldMean mu t d)^2 + _ ≤ _ at henergy
  change _ ≤ (2*n+1) *
    ‖(WithLp.toLp 2 (fun i => qsiExactResponseRow mu t i-qsiSlowResponseRow mu t i) :
      EuclideanSpace ℝ Quad)‖^2 + _
  dsimp [qsiOneTimeMean] at h
  linarith

/-- Normalization connects the genuine transport upper bound to the already
proved source coefficients and endpoint clock, without using a Bures definition. -/
theorem qsi_one_time_normalized_transport_upper
    (mu a b c : ℝ) {n t V : ℝ} (ht : 0 ≤ t) (hV : 0 < V)
    {d : EuclideanSpace ℝ Quad} {C : Mat2} (hin : QSIInputAdmissible n d C)
    (hD : (qsiDiffusionMatrix a b c).PosSemidef) :
    (wasserstein2Sq
      (qsiExactFieldLaw mu t d C (qsiDiffusionMatrix a b c))
      (qsiSlowFieldLaw mu t d C (qsiDiffusionMatrix a b c))).toReal / V ≤
      qsiActualSlowUpperSq mu n a b c V t := by
  exact div_le_div_of_nonneg_right (qsi_one_time_transport_upper mu a b c ht hin hD) hV.le

/-- The coherent lower witness now refers to the actual full and slow
one-time laws with their realized covariance, rather than free variances. -/
theorem qsi_one_time_coherent_lower {mu n : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (hn : 0 ≤ n) (t a b c : ℝ) :
    2*n*‖qsiFastVector mu‖^2 * Real.exp (2*qsiLambdaFast mu*t) ≤
      (wasserstein2Sq
        (qsiExactFieldLaw mu t (qsiCoherentVector mu n) vacuumCovariance (qsiDiffusionMatrix a b c))
        (qsiSlowFieldLaw mu t (qsiCoherentVector mu n) vacuumCovariance (qsiDiffusionMatrix a b c))).toReal :=
  qsi_coherent_gaussian_mean_lower hmu hl hn t _ _

end Mukanov


namespace Mukanov
open MeasureTheory Set
open scoped Matrix.Norms.L2Operator

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ]

def finiteMatrixEntryCLM (i j : ι) : Matrix ι ι ℝ →L[ℝ] ℝ where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

lemma finiteMatrix_integral_entry (K : ℝ → Matrix ι ι ℝ) (hK : Continuous K)
    (a b : ℝ) (i j : ι) :
    (∫ s in a..b, K s) i j = ∫ s in a..b, K s i j := by
  exact ((finiteMatrixEntryCLM i j).intervalIntegral_comp_comm (hK.intervalIntegrable a b)).symm

def finiteMatrixSubmatrixCLM (sel : κ → ι) : Matrix ι ι ℝ →L[ℝ] Matrix κ κ ℝ where
  toFun A := A.submatrix sel sel
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by unfold Matrix.submatrix; fun_prop

@[simp] theorem finiteMatrixSubmatrixCLM_apply (sel : κ → ι) (A : Matrix ι ι ℝ) :
    finiteMatrixSubmatrixCLM sel A = A.submatrix sel sel := rfl

lemma covariance_congruence_submatrix (R : Matrix ι Quad ℝ) (D : Mat2) (sel : κ → ι) :
    (R * D * Matrix.transpose R).submatrix sel sel =
      R.submatrix sel id * D * Matrix.transpose (R.submatrix sel id) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply]

lemma finiteNoiseGram_kernel_continuous (D : Mat2) {K : ℝ → Matrix ι Quad ℝ}
    (hK : Continuous K) : Continuous (fun s => K s * D * Matrix.transpose (K s)) :=
  by fun_prop

/-- A finite observation marginal commutes with the continuous shared-noise
Gram integral. This preserves its exact cross-covariance block. -/
theorem finiteNoiseGram_submatrix (D : Mat2) {K : ℝ → Matrix ι Quad ℝ}
    (hK : Continuous K) (T : ℝ) (sel : κ → ι) :
    (finiteNoiseGram D K T).submatrix sel sel =
      finiteNoiseGram D (fun s => (K s).submatrix sel id) T := by
  have hc := finiteNoiseGram_kernel_continuous D hK
  have h := (finiteMatrixSubmatrixCLM sel).intervalIntegral_comp_comm
    (μ := volume) (hc.intervalIntegrable 0 T)
  calc
    _ = ∫ s in (0:ℝ)..T, (K s * D * Matrix.transpose (K s)).submatrix sel sel := by
      simpa only [finiteNoiseGram, finiteMatrixSubmatrixCLM_apply] using h.symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro s _
      exact covariance_congruence_submatrix (K s) D sel

@[simp] theorem finiteNoiseGram_zero_kernel (D : Mat2) (T : ℝ) :
    finiteNoiseGram D (fun _ => (0 : Matrix ι Quad ℝ)) T = 0 := by
  simp [finiteNoiseGram]

/-- Continuous lag kernels split into independent past and new-noise intervals.
No time discretization is used, and zero-length intervals are included. -/
theorem finiteNoiseGram_shift (D : Mat2) {K : ℝ → Matrix ι Quad ℝ}
    (hK : Continuous K) (u h : ℝ) :
    finiteNoiseGram D (fun s => K (s+h)) u + finiteNoiseGram D K h =
      finiteNoiseGram D K (u+h) := by
  let F : ℝ → Matrix ι ι ℝ := fun s => K s * D * Matrix.transpose (K s)
  have hc : Continuous F := finiteNoiseGram_kernel_continuous D hK
  have hs := intervalIntegral.integral_comp_add_right F h (a := 0) (b := u)
  rw [zero_add] at hs
  change (∫ s in (0:ℝ)..u, F (s+h)) + (∫ s in (0:ℝ)..h, F s) =
    ∫ s in (0:ℝ)..u+h, F s
  rw [hs, add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 h)
    (hc.intervalIntegrable h (u+h))

end Mukanov


namespace Mukanov
open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

/-- First coordinate labels observation time; second labels exact versus slow. -/
abbrev QSIJointIndex := Quad × Quad

def qsiTimeSelect (q : Quad) (p : Quad) : QSIJointIndex := (q,p)
def qsiProtocolSelect (p : Quad) (q : Quad) : QSIJointIndex := (q,p)

def qsiObservationTime (u h : ℝ) (q : Quad) : ℝ := if q = 0 then u else u+h

noncomputable def qsiTwoTimeResponse (mu u h : ℝ) : Matrix QSIJointIndex Quad ℝ :=
  fun q j => qsiOneTimeResponse mu (qsiObservationTime u h q.1) q.2 j

/-- Both observation times receive the same noise before the first observation.
Using lag s at u, the later observation u+h has lag s+h. -/
noncomputable def qsiTwoTimeEarlyKernel (mu h s : ℝ) : Matrix QSIJointIndex Quad ℝ :=
  fun q j => qsiOneTimeKernel mu (if q.1 = 0 then s else s+h) q.2 j

/-- Noise between the two observations contributes only to the later one. -/
noncomputable def qsiTwoTimeLateKernel (mu s : ℝ) : Matrix QSIJointIndex Quad ℝ :=
  fun q j => if q.1 = 0 then 0 else qsiOneTimeKernel mu s q.2 j

noncomputable def qsiTwoTimeMean (mu u h : ℝ) (d : EuclideanSpace ℝ Quad) :
    EuclideanSpace ℝ QSIJointIndex :=
  WithLp.toLp 2 (fun q => qsiOneTimeMean mu (qsiObservationTime u h q.1) d q.2)

/-- Full four-dimensional joint covariance of the exact and reduced fields at
two times. Independent time increments are added, not independent observations. -/
noncomputable def qsiTwoTimeCovariance (mu u h : ℝ) (C D : Mat2) :
    Matrix QSIJointIndex QSIJointIndex ℝ :=
  finiteJointCovariance (qsiTwoTimeResponse mu u h) C D (qsiTwoTimeEarlyKernel mu h) u +
    finiteNoiseGram D (qsiTwoTimeLateKernel mu) h

noncomputable def qsiTwoTimeJointLaw (mu u h : ℝ) (d : EuclideanSpace ℝ Quad) (C D : Mat2) :
    Measure (EuclideanSpace ℝ QSIJointIndex) :=
  multivariateGaussian (qsiTwoTimeMean mu u h d) (qsiTwoTimeCovariance mu u h C D)

lemma qsiTwoTimeEarlyKernel_continuous (mu h : ℝ) : Continuous (qsiTwoTimeEarlyKernel mu h) := by
  have hc := qsiOneTimeKernel_continuous mu
  unfold qsiTwoTimeEarlyKernel
  apply continuous_pi
  intro q
  apply continuous_pi
  intro j
  by_cases hq : q.1 = 0 <;> simp only [hq, if_true, if_false] <;> fun_prop

lemma qsiTwoTimeLateKernel_continuous (mu : ℝ) : Continuous (qsiTwoTimeLateKernel mu) := by
  have hc := qsiOneTimeKernel_continuous mu
  unfold qsiTwoTimeLateKernel
  apply continuous_pi
  intro q
  apply continuous_pi
  intro j
  by_cases hq : q.1 = 0 <;> simp only [hq, if_true, if_false] <;> fun_prop

theorem qsiTwoTimeCovariance_posSemidef (mu : ℝ) {u h : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h)
    {C D : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    (qsiTwoTimeCovariance mu u h C D).PosSemidef :=
  (finiteJointCovariance_posSemidef _ hC hD _ hu).add (finiteNoiseGram_posSemidef hD _ hh)

lemma qsiTwoTimeResponse_select (mu u h : ℝ) (q : Quad) :
    (qsiTwoTimeResponse mu u h).submatrix (qsiTimeSelect q) id =
      qsiOneTimeResponse mu (qsiObservationTime u h q) := rfl

lemma qsiTwoTimeEarlyKernel_first (mu h s : ℝ) :
    (qsiTwoTimeEarlyKernel mu h s).submatrix (qsiTimeSelect 0) id = qsiOneTimeKernel mu s := by
  ext i j
  simp [qsiTwoTimeEarlyKernel, qsiTimeSelect, Matrix.submatrix_apply]

lemma qsiTwoTimeEarlyKernel_second (mu h s : ℝ) :
    (qsiTwoTimeEarlyKernel mu h s).submatrix (qsiTimeSelect 1) id = qsiOneTimeKernel mu (s+h) := by
  ext i j
  simp [qsiTwoTimeEarlyKernel, qsiTimeSelect, Matrix.submatrix_apply]

lemma qsiTwoTimeLateKernel_first (mu s : ℝ) :
    (qsiTwoTimeLateKernel mu s).submatrix (qsiTimeSelect 0) id = 0 := by
  ext i j
  simp [qsiTwoTimeLateKernel, qsiTimeSelect, Matrix.submatrix_apply]

lemma qsiTwoTimeLateKernel_second (mu s : ℝ) :
    (qsiTwoTimeLateKernel mu s).submatrix (qsiTimeSelect 1) id = qsiOneTimeKernel mu s := by
  ext i j
  simp [qsiTwoTimeLateKernel, qsiTimeSelect, Matrix.submatrix_apply]

/-- The first-time block is exactly the previously constructed actual joint
law covariance. There is no approximation or cross-noise truncation. -/
theorem qsiTwoTimeCovariance_first (mu u h : ℝ) (C D : Mat2) :
    (qsiTwoTimeCovariance mu u h C D).submatrix (qsiTimeSelect 0) (qsiTimeSelect 0) =
      qsiOneTimeCovariance mu u C D := by
  unfold qsiTwoTimeCovariance finiteJointCovariance
  simp only [Matrix.submatrix_add, Pi.add_apply]
  rw [covariance_congruence_submatrix,
    finiteNoiseGram_submatrix D (qsiTwoTimeEarlyKernel_continuous mu h),
    finiteNoiseGram_submatrix D (qsiTwoTimeLateKernel_continuous mu)]
  simp only [qsiTwoTimeResponse_select, qsiTwoTimeEarlyKernel_first,
    qsiTwoTimeLateKernel_first, finiteNoiseGram_zero_kernel, add_zero]
  rfl

/-- Exact consistency of the later-time marginal follows by continuous
integral splitting. The formula includes h=0. -/
theorem qsiTwoTimeCovariance_second (mu u h : ℝ) (C D : Mat2) :
    (qsiTwoTimeCovariance mu u h C D).submatrix (qsiTimeSelect 1) (qsiTimeSelect 1) =
      qsiOneTimeCovariance mu (u+h) C D := by
  unfold qsiTwoTimeCovariance finiteJointCovariance
  simp only [Matrix.submatrix_add, Pi.add_apply]
  rw [covariance_congruence_submatrix,
    finiteNoiseGram_submatrix D (qsiTwoTimeEarlyKernel_continuous mu h),
    finiteNoiseGram_submatrix D (qsiTwoTimeLateKernel_continuous mu)]
  simp only [qsiTwoTimeResponse_select, qsiTwoTimeEarlyKernel_second, qsiTwoTimeLateKernel_second]
  rw [add_assoc, finiteNoiseGram_shift D (qsiOneTimeKernel_continuous mu)]
  simp [qsiObservationTime, qsiOneTimeCovariance, finiteJointCovariance]

lemma qsiTwoTimeCovariance_same_time (mu u h : ℝ) (C D : Mat2) (q : Quad) (i j : Quad) :
    qsiTwoTimeCovariance mu u h C D (q,i) (q,j) =
      qsiOneTimeCovariance mu (qsiObservationTime u h q) C D i j := by
  fin_cases q
  · exact congrArg (fun A : Mat2 => A i j) (qsiTwoTimeCovariance_first mu u h C D)
  · simpa [qsiObservationTime, Matrix.submatrix_apply, qsiTimeSelect] using
      congrArg (fun A : Mat2 => A i j) (qsiTwoTimeCovariance_second mu u h C D)

end Mukanov

namespace Mukanov
open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

/-- Source one-time common-sample cost, before minimizing over couplings. -/
lemma qsi_one_time_common_cost_bound (mu a b c : ℝ) {n t : ℝ} (ht : 0 ≤ t)
    {d : EuclideanSpace ℝ Quad} {C : Mat2} (hin : QSIInputAdmissible n d C)
    (hD : (qsiDiffusionMatrix a b c).PosSemidef) :
    (qsiExactFieldMean mu t d-qsiSlowFieldMean mu t d)^2 +
      qsiOneTimeCovariance mu t C (qsiDiffusionMatrix a b c) 0 0 +
      qsiOneTimeCovariance mu t C (qsiDiffusionMatrix a b c) 1 1 -
      2*qsiOneTimeCovariance mu t C (qsiDiffusionMatrix a b c) 0 1 ≤
      (2*n+1) * ‖(WithLp.toLp 2 (qsiExactResponseRow mu t-qsiSlowResponseRow mu t) :
        EuclideanSpace ℝ Quad)‖^2 + qsiSynchronousNoiseError mu a b c t := by
  have hcov := qsiOneTimeCovariance_posSemidef mu ht (quantumCovariance_real_posSemidef hin.1) hD
  have hs := (Matrix.isHermitian_iff_isSymm.mp hcov.isHermitian).apply 0 1
  have hv := qsiOneTimeCovariance_difference mu a b c t C
  change qsiOneTimeCovariance mu t C (qsiDiffusionMatrix a b c) 0 0 +
    qsiOneTimeCovariance mu t C (qsiDiffusionMatrix a b c) 1 1 -
    qsiOneTimeCovariance mu t C (qsiDiffusionMatrix a b c) 0 1 -
    qsiOneTimeCovariance mu t C (qsiDiffusionMatrix a b c) 1 0 = _ at hv
  rw [hs] at hv
  have he := row_input_energy_bound hin
    (fun i => qsiExactResponseRow mu t i-qsiSlowResponseRow mu t i)
  rw [← qsi_response_mean_difference_sum] at he
  change _ ≤ (2*n+1) * ‖(WithLp.toLp 2
    (fun i => qsiExactResponseRow mu t i-qsiSlowResponseRow mu t i) : EuclideanSpace ℝ Quad)‖^2 + _
  linarith

/-- A two-time exact or reduced law is a marginal of one and the same
four-dimensional Gaussian, with its complete submatrix covariance. -/
noncomputable def qsiTwoTimeFieldLaw (mu u h : ℝ) (d : EuclideanSpace ℝ Quad)
    (C D : Mat2) (p : Quad) : Measure (EuclideanSpace ℝ Quad) :=
  multivariateGaussian (gaussianSelectCLM (qsiProtocolSelect p) (qsiTwoTimeMean mu u h d))
    ((qsiTwoTimeCovariance mu u h C D).submatrix (qsiProtocolSelect p) (qsiProtocolSelect p))

theorem qsiTwoTimeJointLaw_protocol_marginal (mu : ℝ) {u h : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h)
    (d : EuclideanSpace ℝ Quad) {C D : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef)
    (p : Quad) :
    Measure.map (gaussianSelectCLM (qsiProtocolSelect p)) (qsiTwoTimeJointLaw mu u h d C D) =
      qsiTwoTimeFieldLaw mu u h d C D p := by
  exact multivariateGaussian_map_select _ (qsiTwoTimeCovariance_posSemidef mu hu hh hC hD) _

lemma qsiObservationTime_nonneg {u h : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h) (q : Quad) :
    0 ≤ qsiObservationTime u h q := by
  fin_cases q <;> simp [qsiObservationTime, hu, add_nonneg hu hh]

/-- The actual two-time Gaussian laws satisfy the continuous-time synchronous
certificate, including the coincident-time case. -/
theorem qsi_two_time_transport_upper (mu a b c : ℝ) {n u h : ℝ}
    (hu : 0 ≤ u) (hh : 0 ≤ h)
    {d : EuclideanSpace ℝ Quad} {C : Mat2} (hin : QSIInputAdmissible n d C)
    (hD : (qsiDiffusionMatrix a b c).PosSemidef) :
    (wasserstein2Sq
      (qsiTwoTimeFieldLaw mu u h d C (qsiDiffusionMatrix a b c) 0)
      (qsiTwoTimeFieldLaw mu u h d C (qsiDiffusionMatrix a b c) 1)).toReal ≤
      ((2*n+1) * ‖(WithLp.toLp 2 (qsiExactResponseRow mu u-qsiSlowResponseRow mu u) :
        EuclideanSpace ℝ Quad)‖^2 + qsiSynchronousNoiseError mu a b c u) +
      ((2*n+1) * ‖(WithLp.toLp 2 (qsiExactResponseRow mu (u+h)-qsiSlowResponseRow mu (u+h)) :
        EuclideanSpace ℝ Quad)‖^2 + qsiSynchronousNoiseError mu a b c (u+h)) := by
  have hcov := qsiTwoTimeCovariance_posSemidef mu hu hh (quantumCovariance_real_posSemidef hin.1) hD
  have hw := gaussianSelect_transport_upper (qsiTwoTimeMean mu u h d) hcov
    (qsiProtocolSelect 0) (qsiProtocolSelect 1)
  change (wasserstein2Sq
    (qsiTwoTimeFieldLaw mu u h d C (qsiDiffusionMatrix a b c) 0)
    (qsiTwoTimeFieldLaw mu u h d C (qsiDiffusionMatrix a b c) 1)).toReal ≤ _ at hw
  have hb : (wasserstein2Sq
    (qsiTwoTimeFieldLaw mu u h d C (qsiDiffusionMatrix a b c) 0)
    (qsiTwoTimeFieldLaw mu u h d C (qsiDiffusionMatrix a b c) 1)).toReal ≤
    ∑ q : Quad, ((qsiExactFieldMean mu (qsiObservationTime u h q) d-
      qsiSlowFieldMean mu (qsiObservationTime u h q) d)^2 +
      qsiOneTimeCovariance mu (qsiObservationTime u h q) C (qsiDiffusionMatrix a b c) 0 0 +
      qsiOneTimeCovariance mu (qsiObservationTime u h q) C (qsiDiffusionMatrix a b c) 1 1 -
      2*qsiOneTimeCovariance mu (qsiObservationTime u h q) C (qsiDiffusionMatrix a b c) 0 1) := by
    simpa [qsiProtocolSelect, qsiTwoTimeMean, qsiOneTimeMean, qsiTwoTimeCovariance_same_time] using hw
  have hc := Finset.sum_le_sum (s := Finset.univ) (fun q _ =>
    qsi_one_time_common_cost_bound mu a b c (qsiObservationTime_nonneg hu hh q) hin hD)
  exact hb.trans (by simpa [Fin.sum_univ_two, qsiObservationTime] using hc)

/-- This is the source bivariate normalized upper estimate. It uses the
sum-of-row bound required for the exact endpoint maximum, not a definition of W2. -/
theorem qsi_two_time_normalized_transport_upper (mu a b c : ℝ) {n u h V : ℝ}
    (hu : 0 ≤ u) (hh : 0 ≤ h) (hV : 0 < V)
    {d : EuclideanSpace ℝ Quad} {C : Mat2} (hin : QSIInputAdmissible n d C)
    (hD : (qsiDiffusionMatrix a b c).PosSemidef) :
    (wasserstein2Sq
      (qsiTwoTimeFieldLaw mu u h d C (qsiDiffusionMatrix a b c) 0)
      (qsiTwoTimeFieldLaw mu u h d C (qsiDiffusionMatrix a b c) 1)).toReal / (2*V) ≤
      (qsiActualSlowUpperSq mu n a b c V u + qsiActualSlowUpperSq mu n a b c V (u+h))/2 := by
  have he := div_le_div_of_nonneg_right
    (qsi_two_time_transport_upper mu a b c hu hh hin hD) (show (0:ℝ) ≤ 2*V by positivity)
  unfold qsiActualSlowUpperSq
  rw [← add_div, div_div, mul_comm V 2]
  exact he

end Mukanov


namespace Mukanov
open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

noncomputable def qsiTwoTimeNoiseCovariance (mu u h : ℝ) (D : Mat2) :
    Matrix QSIJointIndex QSIJointIndex ℝ :=
  finiteNoiseGram D (qsiTwoTimeEarlyKernel mu h) u +
    finiteNoiseGram D (qsiTwoTimeLateKernel mu) h

/-- Initial correlations and independent noise increments give the full
source covariance decomposition. -/
theorem qsiTwoTimeCovariance_decomposition (mu u h : ℝ) (C D : Mat2) :
    qsiTwoTimeCovariance mu u h C D =
      qsiTwoTimeResponse mu u h * C * Matrix.transpose (qsiTwoTimeResponse mu u h) +
      qsiTwoTimeNoiseCovariance mu u h D := by
  simp [qsiTwoTimeCovariance, finiteJointCovariance, qsiTwoTimeNoiseCovariance, add_assoc]

theorem qsiTwoTimeNoiseCovariance_posSemidef (mu : ℝ) {u h : ℝ}
    (hu : 0 ≤ u) (hh : 0 ≤ h) {D : Mat2} (hD : D.PosSemidef) :
    (qsiTwoTimeNoiseCovariance mu u h D).PosSemidef :=
  (finiteNoiseGram_posSemidef hD _ hu).add (finiteNoiseGram_posSemidef hD _ hh)

lemma qsiTwoTimeNoise_same_time (mu u h : ℝ) (D : Mat2) (q i j : Quad) :
    qsiTwoTimeNoiseCovariance mu u h D (q,i) (q,j) =
      finiteNoiseGram D (qsiOneTimeKernel mu) (qsiObservationTime u h q) i j := by
  have he := qsiTwoTimeCovariance_same_time mu u h 0 D q i j
  simpa only [qsiTwoTimeCovariance, qsiOneTimeCovariance, finiteJointCovariance,
    Matrix.mul_zero, Matrix.zero_mul, zero_add, qsiTwoTimeNoiseCovariance] using he

/-- The cross-time block contains the common past noise. The new independent
increment has zero first-observation row, rather than being discarded. -/
theorem qsiTwoTimeNoise_cross_integral (mu u h : ℝ) (D : Mat2) (p q : Quad) :
    qsiTwoTimeNoiseCovariance mu u h D (0,p) (1,q) =
      ∫ s in (0:ℝ)..u,
        (qsiOneTimeKernel mu s * D * Matrix.transpose (qsiOneTimeKernel mu (s+h))) p q := by
  have he := finiteMatrix_integral_entry _
    (finiteNoiseGram_kernel_continuous D (qsiTwoTimeEarlyKernel_continuous mu h)) 0 u (0,p) (1,q)
  have hl := finiteMatrix_integral_entry _
    (finiteNoiseGram_kernel_continuous D (qsiTwoTimeLateKernel_continuous mu)) 0 h (0,p) (1,q)
  change (∫ s in (0:ℝ)..u, qsiTwoTimeEarlyKernel mu h s * D *
    Matrix.transpose (qsiTwoTimeEarlyKernel mu h s)) (0,p) (1,q) +
    (∫ s in (0:ℝ)..h, qsiTwoTimeLateKernel mu s * D *
    Matrix.transpose (qsiTwoTimeLateKernel mu s)) (0,p) (1,q) = _
  rw [he, hl]
  have hz : (∫ s in (0:ℝ)..h, (qsiTwoTimeLateKernel mu s * D *
      Matrix.transpose (qsiTwoTimeLateKernel mu s)) (0,p) (1,q)) = 0 := by
    simp [qsiTwoTimeLateKernel, Matrix.mul_apply, Matrix.transpose_apply]
  rw [hz, add_zero]
  apply intervalIntegral.integral_congr
  intro s _
  simp [qsiTwoTimeEarlyKernel, Matrix.mul_apply, Matrix.transpose_apply]

/-- Multiplication by a fixed right factor and coordinate evaluation commute
with the actual Bochner integral. -/
def matrix2RightEntryCLM (B : Mat2) (i j : Quad) : Mat2 →L[ℝ] ℝ where
  toFun A := (A*B) i j
  map_add' A C := by simp [Matrix.add_mul]
  map_smul' r A := by simp [Matrix.smul_mul]
  cont := by fun_prop

@[simp] theorem matrix2RightEntryCLM_apply (B A : Mat2) (i j : Quad) :
    matrix2RightEntryCLM B i j A = (A*B) i j := rfl

lemma qsiOneTimeKernel_exact_cross (mu s h : ℝ) (D : Mat2) (hmu : 0 ≤ mu) :
    (qsiOneTimeKernel mu s * D * Matrix.transpose (qsiOneTimeKernel mu (s+h))) 0 0 =
      mu * ((qsiXMatrix mu s * D * Matrix.transpose (qsiXMatrix mu s)) *
        Matrix.transpose (qsiXMatrix mu h)) 0 0 := by
  calc
    _ = Real.sqrt mu ^ 2 *
        (qsiXMatrix mu s * D * Matrix.transpose (qsiXMatrix mu (s+h))) 0 0 := by
      simp [qsiOneTimeKernel, Mat2.ofEntries, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      ring
    _ = _ := by
      rw [Real.sq_sqrt hmu, qsiXMatrix_semigroup]
      simp only [Mat2.transpose, Matrix.transpose_mul, mul_assoc]

/-- Exact source cross covariance mu e_q^T Y(u) X(h)^T e_q. This identifies
the full two-time Gaussian law with the manuscript's OU field law. -/
theorem qsiTwoTimeNoise_exact_cross (mu u h : ℝ) (D : Mat2) (hmu : 0 ≤ mu) :
    qsiTwoTimeNoiseCovariance mu u h D (0,0) (1,0) =
      mu * (qsiNoise mu u D * Matrix.transpose (qsiXMatrix mu h)) 0 0 := by
  rw [qsiTwoTimeNoise_cross_integral]
  simp only [qsiOneTimeKernel_exact_cross mu _ h D hmu]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have he := (matrix2RightEntryCLM (Matrix.transpose (qsiXMatrix mu h)) 0 0).intervalIntegral_comp_comm (μ := volume) ((qsiNoiseKernel_continuous mu D).intervalIntegrable 0 u)
  simpa only [matrix2RightEntryCLM_apply, qsiNoise_eq_integral, Mat2.transpose] using he

lemma qsiOneTimeKernel_slow_cross (mu s h : ℝ) (D : Mat2) :
    (qsiOneTimeKernel mu s * D * Matrix.transpose (qsiOneTimeKernel mu (s+h))) 1 1 =
      Real.exp (h*qsiLambdaSlow mu) *
        (qsiOneTimeKernel mu s * D * Matrix.transpose (qsiOneTimeKernel mu s)) 1 1 := by
  simp [qsiOneTimeKernel, Mat2.ofEntries, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.vecMul, dotProduct, Fin.sum_univ_two, add_mul, Real.exp_add]
  ring

/-- Source reduced cross covariance Y_s(u) exp(lambda_s h). -/
theorem qsiTwoTimeNoise_slow_cross (mu u h : ℝ) (D : Mat2) :
    qsiTwoTimeNoiseCovariance mu u h D (0,1) (1,1) =
      finiteNoiseGram D (qsiOneTimeKernel mu) u 1 1 * Real.exp (h*qsiLambdaSlow mu) := by
  rw [qsiTwoTimeNoise_cross_integral]
  simp only [qsiOneTimeKernel_slow_cross]
  rw [intervalIntegral.integral_const_mul]
  have he := matrix2_integral_entry _ (qsiOneTimeNoiseKernel_continuous mu D) 0 u 1 1
  have he2 : finiteNoiseGram D (qsiOneTimeKernel mu) u 1 1 =
      ∫ s in (0:ℝ)..u, (qsiOneTimeKernel mu s * D * Matrix.transpose (qsiOneTimeKernel mu s)) 1 1 := by
    simpa only [finiteNoiseGram, Mat2.transpose] using he
  rw [he2, mul_comm]

end Mukanov

namespace Mukanov
open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

/-- The slow projected diffusion and its integrated field variance. -/
noncomputable def qsiSlowDiffusion (mu a b c : ℝ) : ℝ := mu*qsiEigenDiffusion mu a b c 0 0
noncomputable def qsiSlowFieldNoise (mu a b c t : ℝ) : ℝ :=
  qsiSlowDiffusion mu a b c * qsiH (2*qsiLambdaSlow mu) t

lemma qsiOneTimeKernel_slow_variance (mu s a b c : ℝ) (hmu : 0 ≤ mu) :
    (qsiOneTimeKernel mu s * qsiDiffusionMatrix a b c *
      Matrix.transpose (qsiOneTimeKernel mu s)) 1 1 =
      qsiSlowDiffusion mu a b c * Real.exp ((2*qsiLambdaSlow mu)*s) := by
  calc
    _ = Real.sqrt mu ^ 2 * Real.exp (s*qsiLambdaSlow mu)^2 *
        qsiEigenDiffusion mu a b c 0 0 := by
      simp [qsiOneTimeKernel, qsiEigenDiffusion, Mat2.ofEntries, Matrix.mul_apply,
        Matrix.transpose_apply, Mat2.transpose, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      ring
    _ = _ := by
      rw [Real.sq_sqrt hmu, pow_two, ← Real.exp_add]
      have he : s*qsiLambdaSlow mu+s*qsiLambdaSlow mu = (2*qsiLambdaSlow mu)*s := by ring
      rw [he]
      unfold qsiSlowDiffusion
      ring

/-- The source reduced OU variance is derived from the actual projected
shared-noise Gram integral. -/
theorem qsiOneTimeNoise_slow_variance {mu : ℝ} (hmu : 0 < mu) (hl : mu < 3/2)
    (a b c t : ℝ) :
    finiteNoiseGram (qsiDiffusionMatrix a b c) (qsiOneTimeKernel mu) t 1 1 =
      qsiSlowFieldNoise mu a b c t := by
  have he := matrix2_integral_entry _
    (qsiOneTimeNoiseKernel_continuous mu (qsiDiffusionMatrix a b c)) 0 t 1 1
  have he2 : finiteNoiseGram (qsiDiffusionMatrix a b c) (qsiOneTimeKernel mu) t 1 1 =
      ∫ s in (0:ℝ)..t, (qsiOneTimeKernel mu s * qsiDiffusionMatrix a b c *
        Matrix.transpose (qsiOneTimeKernel mu s)) 1 1 := by
    simpa only [finiteNoiseGram, Mat2.transpose] using he
  rw [he2]
  simp only [qsiOneTimeKernel_slow_variance mu _ a b c hmu.le]
  rw [intervalIntegral.integral_const_mul]
  have hs : qsiLambdaSlow mu < 0 := by simpa using qsiEigenvalue_neg hmu hl 0
  exact congrArg (fun z => qsiSlowDiffusion mu a b c*z)
    (qsiH_eq_integral (mul_ne_zero (by norm_num) hs.ne) t).symm

/-- Written exactly in the exponential convention of the source scalar law. -/
theorem qsiSlowFieldNoise_source_formula (mu a b c t : ℝ) :
    qsiSlowFieldNoise mu a b c t =
      qsiSlowDiffusion mu a b c * (1-Real.exp (2*qsiLambdaSlow mu*t))/(-2*qsiLambdaSlow mu) := by
  unfold qsiSlowFieldNoise qsiH
  ring

noncomputable def qsiSourceExactNoise (mu u h : ℝ) (D : Mat2) : Mat2 :=
  Mat2.ofEntries (mu*qsiNoise mu u D 0 0)
    (mu*(qsiNoise mu u D * Matrix.transpose (qsiXMatrix mu h)) 0 0)
    (mu*(qsiNoise mu u D * Matrix.transpose (qsiXMatrix mu h)) 0 0)
    (mu*qsiNoise mu (u+h) D 0 0)

noncomputable def qsiSourceSlowNoise (mu a b c u h : ℝ) : Mat2 :=
  Mat2.ofEntries (qsiSlowFieldNoise mu a b c u)
    (qsiSlowFieldNoise mu a b c u * Real.exp (h*qsiLambdaSlow mu))
    (qsiSlowFieldNoise mu a b c u * Real.exp (h*qsiLambdaSlow mu))
    (qsiSlowFieldNoise mu a b c (u+h))

/-- Every entry of the exact source bivariate noise matrix, including its
cross covariance, is a marginal of the shared Gaussian construction. -/
theorem qsiTwoTimeNoise_source_exact (mu : ℝ) {u h : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h)
    {D : Mat2} (hD : D.PosSemidef) (hmu : 0 ≤ mu) :
    (qsiTwoTimeNoiseCovariance mu u h D).submatrix (qsiProtocolSelect 0) (qsiProtocolSelect 0) =
      qsiSourceExactNoise mu u h D := by
  have hs := (Matrix.isHermitian_iff_isSymm.mp
    (qsiTwoTimeNoiseCovariance_posSemidef mu hu hh hD).isHermitian).apply (0,0) (1,0)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.submatrix_apply, qsiProtocolSelect, qsiSourceExactNoise,
      Mat2.ofEntries, qsiTwoTimeNoise_same_time, qsiObservationTime,
      qsiOneTimeNoise_exact_variance mu _ D hmu, qsiTwoTimeNoise_exact_cross mu u h D hmu, hs]

/-- Every entry of the source reduced bivariate noise matrix is retained. -/
theorem qsiTwoTimeNoise_source_slow {mu u h a b c : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (hu : 0 ≤ u) (hh : 0 ≤ h)
    (hD : (qsiDiffusionMatrix a b c).PosSemidef) :
    (qsiTwoTimeNoiseCovariance mu u h (qsiDiffusionMatrix a b c)).submatrix
      (qsiProtocolSelect 1) (qsiProtocolSelect 1) = qsiSourceSlowNoise mu a b c u h := by
  have hs := (Matrix.isHermitian_iff_isSymm.mp
    (qsiTwoTimeNoiseCovariance_posSemidef mu hu hh hD).isHermitian).apply (0,1) (1,1)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.submatrix_apply, qsiProtocolSelect, qsiSourceSlowNoise,
      Mat2.ofEntries, qsiTwoTimeNoise_same_time, qsiObservationTime,
      qsiTwoTimeNoise_slow_cross, qsiOneTimeNoise_slow_variance hmu hl, hs]

/-- The full exact law has precisely M_ex C M_ex^T + K_ex, not a formal
covariance proxy or an independent-observation replacement. -/
theorem qsiTwoTimeFieldLaw_source_exact (mu : ℝ) {u h : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h)
    (d : EuclideanSpace ℝ Quad) (C : Mat2) {D : Mat2} (hD : D.PosSemidef) (hmu : 0 ≤ mu) :
    qsiTwoTimeFieldLaw mu u h d C D 0 =
      multivariateGaussian (gaussianSelectCLM (qsiProtocolSelect 0) (qsiTwoTimeMean mu u h d))
        ((qsiTwoTimeResponse mu u h).submatrix (qsiProtocolSelect 0) id * C *
          Matrix.transpose ((qsiTwoTimeResponse mu u h).submatrix (qsiProtocolSelect 0) id) +
          qsiSourceExactNoise mu u h D) := by
  unfold qsiTwoTimeFieldLaw
  rw [qsiTwoTimeCovariance_decomposition]
  simp only [Matrix.submatrix_add, Pi.add_apply, covariance_congruence_submatrix]
  rw [qsiTwoTimeNoise_source_exact mu hu hh hD hmu]

theorem qsiTwoTimeFieldLaw_source_slow {mu u h a b c : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (hu : 0 ≤ u) (hh : 0 ≤ h)
    (d : EuclideanSpace ℝ Quad) (C : Mat2)
    (hD : (qsiDiffusionMatrix a b c).PosSemidef) :
    qsiTwoTimeFieldLaw mu u h d C (qsiDiffusionMatrix a b c) 1 =
      multivariateGaussian (gaussianSelectCLM (qsiProtocolSelect 1) (qsiTwoTimeMean mu u h d))
        ((qsiTwoTimeResponse mu u h).submatrix (qsiProtocolSelect 1) id * C *
          Matrix.transpose ((qsiTwoTimeResponse mu u h).submatrix (qsiProtocolSelect 1) id) +
          qsiSourceSlowNoise mu a b c u h) := by
  unfold qsiTwoTimeFieldLaw
  rw [qsiTwoTimeCovariance_decomposition]
  simp only [Matrix.submatrix_add, Pi.add_apply, covariance_congruence_submatrix]
  rw [qsiTwoTimeNoise_source_slow hmu hl hu hh hD]

end Mukanov


namespace Mukanov
open Set

/-- Suffix condition on the upper certificate U, not on the optimized true
Wasserstein error. This distinction is part of the manuscript's definition. -/
def qsiUpperSuffix (U : ℝ → ℝ) (M eta N : ℝ) : Prop :=
  N ∈ Icc 0 M ∧ ∀ t ∈ Icc N M, U t ≤ eta

/-- The certified clock is an extended nonnegative real. Its empty admissible
set has infimum +infinity, exactly as in the source. -/
noncomputable def qsiCertifiedAccuracyTime (U : ℝ → ℝ) (M eta : ℝ) : ENNReal :=
  sInf (ENNReal.ofReal '' {N : ℝ | qsiUpperSuffix U M eta N})

/-- Equivalence with the manuscript supremum, under its finite-window
boundedness condition. No redefinition of the certified clock is hidden here. -/
theorem qsiUpperSuffix_iff_sup {U : ℝ → ℝ} {M eta N : ℝ}
    (hNM : N ∈ Icc 0 M) (hb : BddAbove (U '' Icc N M)) :
    qsiUpperSuffix U M eta N ↔ sSup (U '' Icc N M) ≤ eta := by
  have hn : (U '' Icc N M).Nonempty := ⟨U N, ⟨N, ⟨le_rfl,hNM.2⟩,rfl⟩⟩
  constructor
  · intro h
    apply csSup_le hn
    rintro z ⟨t,ht,rfl⟩
    exact h.2 t ht
  · intro h
    refine ⟨hNM, ?_⟩
    intro t ht
    exact (le_csSup hb ⟨t,ht,rfl⟩).trans h

theorem qsiCertifiedAccuracyTime_le {U : ℝ → ℝ} {M eta N : ℝ}
    (hN : qsiUpperSuffix U M eta N) :
    qsiCertifiedAccuracyTime U M eta ≤ ENNReal.ofReal N :=
  sInf_le ⟨N,hN,rfl⟩

theorem qsiCertifiedAccuracyTime_empty {U : ℝ → ℝ} {M eta : ℝ}
    (h : ∀ N, ¬ qsiUpperSuffix U M eta N) :
    qsiCertifiedAccuracyTime U M eta = ⊤ := by
  have he : {N : ℝ | qsiUpperSuffix U M eta N} = ∅ := by
    ext N
    simp [h N]
  simp [qsiCertifiedAccuracyTime, he]

/-- A lower witness to genuine error excludes earlier upper-certified suffixes
only after the genuine-error-to-upper-bound inequality has been supplied. -/
theorem qsiCertifiedAccuracyTime_ge_of_true_failure
    {U Dtrue : ℝ → ℝ} {M eta t : ℝ}
    (htM : t ≤ M) (hDU : Dtrue t ≤ U t) (hfail : eta < Dtrue t) :
    ENNReal.ofReal t ≤ qsiCertifiedAccuracyTime U M eta := by
  apply le_sInf
  rintro z ⟨N,hN,rfl⟩
  apply ENNReal.ofReal_le_ofReal
  by_contra hn
  have hNt : N ≤ t := (lt_of_not_ge hn).le
  exact (not_lt_of_ge (hN.2 t ⟨hNt,htM⟩)) (hfail.trans_le hDU)

/-- Monotonicity of the certified clock with respect to a pointwise increase
of the upper bound. -/
theorem qsiCertifiedAccuracyTime_mono {U V : ℝ → ℝ} {M eta : ℝ}
    (hUV : ∀ t ∈ Icc 0 M, U t ≤ V t) :
    qsiCertifiedAccuracyTime U M eta ≤ qsiCertifiedAccuracyTime V M eta := by
  apply le_sInf
  rintro z ⟨N,hN,rfl⟩
  apply qsiCertifiedAccuracyTime_le
  refine ⟨hN.1, ?_⟩
  intro t ht
  exact (hUV t ⟨hN.1.1.trans ht.1,ht.2⟩).trans (hN.2 t ht)

/-- The slow single-exponential upper bound is nonnegative at physical times. -/
theorem slowUpperSq_nonneg {lam a b t : ℝ} (hlam : lam < 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) : 0 ≤ slowUpperSq lam a b t := by
  have he0 := (Real.exp_pos (2*lam*t)).le
  have he1 : Real.exp (2*lam*t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 := mul_nonneg ha he0
  have h2 := mul_nonneg hb (sub_nonneg.mpr he1)
  unfold slowUpperSq
  nlinarith

/-- The source continuous-time slow bound as a real nonnegative function. -/
noncomputable def qsiSlowUpper (lam a b t : ℝ) : ℝ :=
  Real.sqrt (slowUpperSq lam a b t)

theorem qsiSlowUpper_continuous (lam a b : ℝ) : Continuous (qsiSlowUpper lam a b) := by
  unfold qsiSlowUpper slowUpperSq
  fun_prop

/-- Endpoint certification controls every point of the full continuous-time
window, including its two endpoints. -/
theorem qsiSlowUpper_suffix_of_endpoints {lam a b N M eta : ℝ}
    (hlam : lam < 0) (hN : N ∈ Icc 0 M) (he : 0 ≤ eta)
    (hleft : slowUpperSq lam a b N ≤ eta^2)
    (hright : slowUpperSq lam a b M ≤ eta^2) :
    qsiUpperSuffix (qsiSlowUpper lam a b) M eta N := by
  refine ⟨hN, ?_⟩
  intro t ht
  have hsq := (slowUpperSq_le_endpointMax hlam hN.2 ht.1 ht.2).trans
    (max_le hleft hright)
  have hs := Real.sqrt_le_sqrt hsq
  simpa [qsiSlowUpper, Real.sqrt_sq he] using hs

/-- The supremum formulation applies to the actual continuous slow upper. -/
theorem qsiSlowUpper_suffix_iff_sup {lam a b M eta N : ℝ} (hN : N ∈ Icc 0 M) :
    qsiUpperSuffix (qsiSlowUpper lam a b) M eta N ↔
      sSup (qsiSlowUpper lam a b '' Icc N M) ≤ eta := by
  apply qsiUpperSuffix_iff_sup hN
  exact isCompact_Icc.bddAbove_image (qsiSlowUpper_continuous lam a b).continuousOn

/-- Upper witness regions are open using only finite-time continuity. -/
theorem qsi_fixed_forward_region_open {P : Type*} [TopologicalSpace P]
    {upper witness etaSq : P → ℝ} (hu : Continuous upper)
    (hw : Continuous witness) (he : Continuous etaSq) :
    IsOpen {p | upper p < etaSq p ∧ 0 < witness p} :=
  (isOpen_lt hu he).inter (isOpen_lt continuous_const hw)

theorem qsi_fixed_reverse_region_open {P : Type*} [TopologicalSpace P]
    {lower witness etaSq : P → ℝ} (hl : Continuous lower)
    (hw : Continuous witness) (he : Continuous etaSq) :
    IsOpen {p | witness p < 0 ∧ etaSq p < lower p} :=
  (isOpen_lt hw continuous_const).inter (isOpen_lt he hl)

end Mukanov


namespace Mukanov
open Set

/-- Failure at the right endpoint makes the admissible set empty. -/
theorem qsiCertifiedAccuracyTime_terminal_failure {U : ℝ → ℝ} {M eta : ℝ}
    (hbad : eta < U M) : qsiCertifiedAccuracyTime U M eta = ⊤ := by
  apply qsiCertifiedAccuracyTime_empty
  intro N hN
  exact (not_lt_of_ge (hN.2 M ⟨hN.1.2,le_rfl⟩)) hbad

/-- Both endpoints within tolerance give the exact zero clock. -/
theorem qsiSlowClock_zero {lam a b M eta : ℝ}
    (hlam : lam < 0) (hM : 0 ≤ M) (he : 0 ≤ eta)
    (h0 : slowUpperSq lam a b 0 ≤ eta^2)
    (hMbound : slowUpperSq lam a b M ≤ eta^2) :
    qsiCertifiedAccuracyTime (qsiSlowUpper lam a b) M eta = 0 := by
  have h := qsiCertifiedAccuracyTime_le
    (qsiSlowUpper_suffix_of_endpoints hlam ⟨le_rfl,hM⟩ he h0 hMbound)
  apply le_antisymm
  · simpa using h
  · exact zero_le

theorem slowUpperSq_strictAnti {lam a b : ℝ} (hlam : lam < 0) (hba : b < a) :
    StrictAnti (slowUpperSq lam a b) := by
  intro t u htu
  have he : Real.exp (2*lam*u) < Real.exp (2*lam*t) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have hp := mul_lt_mul_of_pos_left he (sub_pos.mpr hba)
  unfold slowUpperSq
  linarith

/-- The source interior crossing lies strictly after zero. -/
theorem slowAccuracyTime_pos {lam a b eta : ℝ} (hlam : lam < 0)
    (hb : b < eta^2) (ha : eta^2 < a) :
    0 < slowAccuracyTime lam a b eta := by
  have hab : 0 < a-b := by linarith
  have hr : 0 < (eta^2-b)/(a-b) := div_pos (sub_pos.mpr hb) hab
  have hr1 : (eta^2-b)/(a-b) < 1 := (div_lt_one hab).mpr (by linarith)
  exact div_pos_of_neg_of_neg (Real.log_neg hr hr1) (by nlinarith)

/-- The logarithmic crossing formula equals the *infimum-defined* source
clock, not merely a substitution into the scalar exponential. -/
theorem qsiSlowClock_interior {lam a b M eta : ℝ} (hlam : lam < 0)
    (he : 0 ≤ eta) (hb : b < eta^2) (ha : eta^2 < a)
    (hCM : slowAccuracyTime lam a b eta ≤ M) :
    qsiCertifiedAccuracyTime (qsiSlowUpper lam a b) M eta =
      ENNReal.ofReal (slowAccuracyTime lam a b eta) := by
  let C := slowAccuracyTime lam a b eta
  have hC : 0 < C := slowAccuracyTime_pos hlam hb ha
  have hab : b < a := hb.trans ha
  have hc : slowUpperSq lam a b C = eta^2 :=
    slowAccuracyTime_hits_tolerance hlam.ne hab.ne'
      (div_pos (sub_pos.mpr hb) (sub_pos.mpr hab))
  have hmono := slowUpperSq_strictAnti hlam hab
  apply le_antisymm
  · apply qsiCertifiedAccuracyTime_le
    apply qsiSlowUpper_suffix_of_endpoints hlam ⟨hC.le,hCM⟩ he hc.le
    exact (hmono.antitone hCM).trans hc.le
  · apply le_sInf
    rintro z ⟨N,hN,rfl⟩
    apply ENNReal.ofReal_le_ofReal
    by_contra hnot
    have hNC : N < C := lt_of_not_ge hnot
    have hhigh : eta^2 < slowUpperSq lam a b N := by
      rw [← hc]
      exact hmono hNC
    have hu := hN.2 N ⟨le_rfl,hN.1.2⟩
    have hsq := Real.sq_sqrt (show 0 ≤ slowUpperSq lam a b N from (sq_nonneg eta).trans hhigh.le)
    have hroot := Real.sqrt_nonneg (slowUpperSq lam a b N)
    unfold qsiSlowUpper at hu
    nlinarith

end Mukanov


/-! Source-faithful worst-input, continuous-window stochastic accuracy.
The distances below use the infimum over all probability couplings. The
Bures expression is not used as a definition, and coincident times are allowed.
-/
namespace Mukanov
open MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.L2Operator

noncomputable def qsiSlowA (mu n V : ℝ) : ℝ :=
  (2*n+1)*‖qsiFastVector mu‖^2/V
noncomputable def qsiSlowB (mu a b c V : ℝ) : ℝ :=
  mu*qsiEigenDiffusion mu a b c 1 1/(-2*qsiLambdaFast mu*V)

/-- The genuine normalized one-time distance of the source laws. -/
noncomputable def qsiOneTimeDistance (mu a b c V t : ℝ)
    (d : EuclideanSpace ℝ Quad) (C : Mat2) : ℝ :=
  Real.sqrt ((wasserstein2Sq
    (qsiExactFieldLaw mu t d C (qsiDiffusionMatrix a b c))
    (qsiSlowFieldLaw mu t d C (qsiDiffusionMatrix a b c))).toReal / V)

/-- Observation arguments are u,v (not u and a time step). u=v is included. -/
noncomputable def qsiTwoTimeDistance (mu a b c V u v : ℝ)
    (d : EuclideanSpace ℝ Quad) (C : Mat2) : ℝ :=
  Real.sqrt ((wasserstein2Sq
    (qsiTwoTimeFieldLaw mu u (v-u) d C (qsiDiffusionMatrix a b c) 0)
    (qsiTwoTimeFieldLaw mu u (v-u) d C (qsiDiffusionMatrix a b c) 1)).toReal / (2*V))

/-- The square-root-of-ratio notation is exactly the source normalization. -/
theorem qsiOneTimeDistance_source_normalization (mu a b c t : ℝ) {V : ℝ}
    (hV : 0 < V) (d : EuclideanSpace ℝ Quad) (C : Mat2) :
    qsiOneTimeDistance mu a b c V t d C =
      Real.sqrt ((wasserstein2Sq
        (qsiExactFieldLaw mu t d C (qsiDiffusionMatrix a b c))
        (qsiSlowFieldLaw mu t d C (qsiDiffusionMatrix a b c))).toReal) / Real.sqrt V := by
  exact Real.sqrt_div ENNReal.toReal_nonneg _

theorem qsiTwoTimeDistance_source_normalization (mu a b c u v : ℝ) {V : ℝ}
    (hV : 0 < V) (d : EuclideanSpace ℝ Quad) (C : Mat2) :
    qsiTwoTimeDistance mu a b c V u v d C =
      Real.sqrt ((wasserstein2Sq
        (qsiTwoTimeFieldLaw mu u (v-u) d C (qsiDiffusionMatrix a b c) 0)
        (qsiTwoTimeFieldLaw mu u (v-u) d C (qsiDiffusionMatrix a b c) 1)).toReal) /
          Real.sqrt (2*V) := by
  exact Real.sqrt_div ENNReal.toReal_nonneg _

/-- Finiteness is proved before interpreting ENNReal.toReal as squared W2. -/
theorem qsiOneTime_transport_finite (mu a b c t : ℝ)
    (d : EuclideanSpace ℝ Quad) (C : Mat2) :
    wasserstein2Sq (qsiExactFieldLaw mu t d C (qsiDiffusionMatrix a b c))
      (qsiSlowFieldLaw mu t d C (qsiDiffusionMatrix a b c)) ≠ ⊤ := by
  unfold qsiExactFieldLaw qsiSlowFieldLaw
  exact wasserstein2Sq_ne_top IsGaussian.memLp_two_id IsGaussian.memLp_two_id

theorem qsiTwoTime_transport_finite (mu a b c u v : ℝ)
    (d : EuclideanSpace ℝ Quad) (C : Mat2) :
    wasserstein2Sq (qsiTwoTimeFieldLaw mu u (v-u) d C (qsiDiffusionMatrix a b c) 0)
      (qsiTwoTimeFieldLaw mu u (v-u) d C (qsiDiffusionMatrix a b c) 1) ≠ ⊤ := by
  unfold qsiTwoTimeFieldLaw
  exact wasserstein2Sq_ne_top IsGaussian.memLp_two_id IsGaussian.memLp_two_id

/-- Actual one-time law -> synchronous coupling -> the source exponential U_S. -/
theorem qsiOneTimeDistance_le_slowUpper {mu n t V : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (ht : 0 ≤ t) (hV : 0 < V)
    (a b c : ℝ) {d : EuclideanSpace ℝ Quad} {C : Mat2}
    (hin : QSIInputAdmissible n d C) (hD : (qsiDiffusionMatrix a b c).PosSemidef) :
    qsiOneTimeDistance mu a b c V t d C ≤
      qsiSlowUpper (qsiLambdaFast mu) (qsiSlowA mu n V) (qsiSlowB mu a b c V) t := by
  have hb := qsi_one_time_normalized_transport_upper mu a b c ht hV hin hD
  rw [qsiActualSlowUpperSq_eq hmu hl hV.ne'] at hb
  exact Real.sqrt_le_sqrt hb

/-- The source bivariate average bound follows from the actual four-coordinate
joint law, without any positive-definiteness assumption. -/
theorem qsiTwoTimeDistance_le_average {mu n u v V : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (hu : 0 ≤ u) (huv : u ≤ v) (hV : 0 < V)
    (a b c : ℝ) {d : EuclideanSpace ℝ Quad} {C : Mat2}
    (hin : QSIInputAdmissible n d C) (hD : (qsiDiffusionMatrix a b c).PosSemidef) :
    qsiTwoTimeDistance mu a b c V u v d C ≤
      Real.sqrt ((slowUpperSq (qsiLambdaFast mu) (qsiSlowA mu n V) (qsiSlowB mu a b c V) u +
        slowUpperSq (qsiLambdaFast mu) (qsiSlowA mu n V) (qsiSlowB mu a b c V) v)/2) := by
  have hb := qsi_two_time_normalized_transport_upper mu a b c hu (sub_nonneg.mpr huv) hV hin hD
  have ht : u+(v-u) = v := by ring
  rw [ht, qsiActualSlowUpperSq_eq hmu hl hV.ne', qsiActualSlowUpperSq_eq hmu hl hV.ne'] at hb
  exact Real.sqrt_le_sqrt hb

/-- Both source distances are bounded for every input and every real pair in
an entire suffix window. There is no temporal mesh or optimizer oracle. -/
theorem qsi_distances_le_endpoint {mu n N M u v V : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (hN : 0 ≤ N)
    (hNu : N ≤ u) (huv : u ≤ v) (hvM : v ≤ M) (hV : 0 < V)
    (a b c : ℝ) {d : EuclideanSpace ℝ Quad} {C : Mat2}
    (hin : QSIInputAdmissible n d C) (hD : (qsiDiffusionMatrix a b c).PosSemidef) :
    max (qsiOneTimeDistance mu a b c V u d C) (qsiTwoTimeDistance mu a b c V u v d C) ≤
      Real.sqrt (max
        (slowUpperSq (qsiLambdaFast mu) (qsiSlowA mu n V) (qsiSlowB mu a b c V) N)
        (slowUpperSq (qsiLambdaFast mu) (qsiSlowA mu n V) (qsiSlowB mu a b c V) M)) := by
  have hu0 := hN.trans hNu
  have huM := huv.trans hvM
  have hNM := hNu.trans huM
  have hlu := slowUpperSq_le_endpointMax (qsi_lambdaFast_neg hmu hl) hNM hNu huM
    (a := qsiSlowA mu n V) (b := qsiSlowB mu a b c V)
  have hlv := slowUpperSq_le_endpointMax (qsi_lambdaFast_neg hmu hl) hNM (hNu.trans huv) hvM
    (a := qsiSlowA mu n V) (b := qsiSlowB mu a b c V)
  apply max_le
  · exact (qsiOneTimeDistance_le_slowUpper hmu hl hu0 hV a b c hin hD).trans
      (Real.sqrt_le_sqrt hlu)
  · exact (qsiTwoTimeDistance_le_average hmu hl hu0 huv hV a b c hin hD).trans
      (Real.sqrt_le_sqrt (by linarith))

/-- Flattening the two source suprema, over G_n and N<=u<=v<=M, does not change
which values are optimized. No finite probe set replaces the whole input set. -/
def qsiDiscrepancyValues (mu n a b c V N M : ℝ) : Set ℝ :=
  {z | ∃ (d : EuclideanSpace ℝ Quad) (C : Mat2) (u v : ℝ),
    QSIInputAdmissible n d C ∧ N ≤ u ∧ u ≤ v ∧ v ≤ M ∧
      z = max (qsiOneTimeDistance mu a b c V u d C) (qsiTwoTimeDistance mu a b c V u v d C)}

noncomputable def qsiTrueDiscrepancy (mu n a b c V N M : ℝ) : ℝ :=
  sSup (qsiDiscrepancyValues mu n a b c V N M)

lemma qsiDiscrepancyValues_nonempty {mu n N M : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (hn : 0 ≤ n) (hNM : N ≤ M) (a b c V : ℝ) :
    (qsiDiscrepancyValues mu n a b c V N M).Nonempty := by
  refine ⟨_, qsiCoherentVector mu n, vacuumCovariance, N, N,
    qsiCoherentVector_admissible hmu hl hn, le_rfl, le_rfl, hNM, rfl⟩

lemma qsiDiscrepancyValues_bddAbove {mu n N M V : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (hN : 0 ≤ N) (hV : 0 < V)
    (a b c : ℝ) (hD : (qsiDiffusionMatrix a b c).PosSemidef) :
    BddAbove (qsiDiscrepancyValues mu n a b c V N M) := by
  refine ⟨Real.sqrt (max
    (slowUpperSq (qsiLambdaFast mu) (qsiSlowA mu n V) (qsiSlowB mu a b c V) N)
    (slowUpperSq (qsiLambdaFast mu) (qsiSlowA mu n V) (qsiSlowB mu a b c V) M)), ?_⟩
  rintro z ⟨d,C,u,v,hin,hNu,huv,hvM,rfl⟩
  exact qsi_distances_le_endpoint hmu hl hN hNu huv hvM hV a b c hin hD

/-- The genuine worst-input discrepancy is controlled by the source endpoint
maximum, with its stated continuous-time and singular-covariance generality. -/
theorem qsi_true_discrepancy_le_endpoint {mu n N M V : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (hn : 0 ≤ n) (hN : 0 ≤ N) (hNM : N ≤ M)
    (hV : 0 < V) (a b c : ℝ) (hD : (qsiDiffusionMatrix a b c).PosSemidef) :
    qsiTrueDiscrepancy mu n a b c V N M ≤
      Real.sqrt (max
        (slowUpperSq (qsiLambdaFast mu) (qsiSlowA mu n V) (qsiSlowB mu a b c V) N)
        (slowUpperSq (qsiLambdaFast mu) (qsiSlowA mu n V) (qsiSlowB mu a b c V) M)) := by
  apply csSup_le (qsiDiscrepancyValues_nonempty hmu hl hn hNM a b c V)
  rintro z ⟨d,C,u,v,hin,hNu,huv,hvM,rfl⟩
  exact qsi_distances_le_endpoint hmu hl hN hNu huv hvM hV a b c hin hD

/-- The source clock still certifies U_S, not a newly defined optimized clock. -/
noncomputable def qsiSourceAccuracyTime (mu n a b c V M eta : ℝ) : ENNReal :=
  qsiCertifiedAccuracyTime
    (qsiSlowUpper (qsiLambdaFast mu) (qsiSlowA mu n V) (qsiSlowB mu a b c V)) M eta

/-- Endpoint certificates imply both genuine worst-input accuracy and an
upper bound on the infimum-defined source onset. -/
theorem qsi_source_accuracy_from_endpoints {mu n N M V eta : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (hn : 0 ≤ n) (hN : N ∈ Icc 0 M)
    (hV : 0 < V) (he : 0 ≤ eta) (a b c : ℝ)
    (hD : (qsiDiffusionMatrix a b c).PosSemidef)
    (hleft : slowUpperSq (qsiLambdaFast mu) (qsiSlowA mu n V) (qsiSlowB mu a b c V) N ≤ eta^2)
    (hright : slowUpperSq (qsiLambdaFast mu) (qsiSlowA mu n V) (qsiSlowB mu a b c V) M ≤ eta^2) :
    qsiTrueDiscrepancy mu n a b c V N M ≤ eta ∧
      qsiSourceAccuracyTime mu n a b c V M eta ≤ ENNReal.ofReal N := by
  constructor
  · have h := (qsi_true_discrepancy_le_endpoint hmu hl hn hN.1 hN.2 hV a b c hD).trans
      (Real.sqrt_le_sqrt (max_le hleft hright))
    simpa only [Real.sqrt_sq he] using h
  · exact qsiCertifiedAccuracyTime_le
      (qsiSlowUpper_suffix_of_endpoints (qsi_lambdaFast_neg hmu hl) hN he hleft hright)

/-- The coherent witness is the mean bound for the actual source laws. -/
noncomputable def qsiCoherentLowerSq (mu n V t : ℝ) : ℝ :=
  2*n*‖qsiFastVector mu‖^2 * Real.exp (2*qsiLambdaFast mu*t) / V

theorem qsiCoherentLower_le_distance {mu n V : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (hn : 0 ≤ n) (hV : 0 < V) (a b c t : ℝ) :
    Real.sqrt (qsiCoherentLowerSq mu n V t) ≤
      qsiOneTimeDistance mu a b c V t (qsiCoherentVector mu n) vacuumCovariance := by
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (qsi_one_time_coherent_lower hmu hl hn t a b c) hV.le)

/-- A certified genuine coherent failure excludes every earlier suffix. The
critical link from actual laws to U_S is a proved theorem, not a hypothesis. -/
theorem qsi_source_accuracy_lower_from_coherent {mu n t M V eta : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (hn : 0 ≤ n) (ht : 0 ≤ t) (htM : t ≤ M)
    (hV : 0 < V) (he : 0 ≤ eta) (a b c : ℝ)
    (hD : (qsiDiffusionMatrix a b c).PosSemidef)
    (hfail : eta^2 < qsiCoherentLowerSq mu n V t) :
    ENNReal.ofReal t ≤ qsiSourceAccuracyTime mu n a b c V M eta := by
  have hlow := qsiCoherentLower_le_distance hmu hl hn hV a b c t
  have hs := Real.sq_sqrt ((sq_nonneg eta).trans hfail.le)
  have hstrict : eta < Real.sqrt (qsiCoherentLowerSq mu n V t) := by
    nlinarith [Real.sqrt_nonneg (qsiCoherentLowerSq mu n V t)]
  exact qsiCertifiedAccuracyTime_ge_of_true_failure
    (Dtrue := fun s => qsiOneTimeDistance mu a b c V s (qsiCoherentVector mu n) vacuumCovariance) htM
    (qsiOneTimeDistance_le_slowUpper hmu hl ht hV a b c
      (qsiCoherentVector_admissible hmu hl hn) hD) (hstrict.trans_le hlow)

/-- The same actual probe lower-bounds the full source worst-input discrepancy. -/
theorem qsi_true_discrepancy_coherent_lower {mu n N M t V : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (hn : 0 ≤ n) (hN : 0 ≤ N)
    (hNt : N ≤ t) (htM : t ≤ M) (hV : 0 < V) (a b c : ℝ)
    (hD : (qsiDiffusionMatrix a b c).PosSemidef) :
    Real.sqrt (qsiCoherentLowerSq mu n V t) ≤ qsiTrueDiscrepancy mu n a b c V N M := by
  have hmem : max
      (qsiOneTimeDistance mu a b c V t (qsiCoherentVector mu n) vacuumCovariance)
      (qsiTwoTimeDistance mu a b c V t t (qsiCoherentVector mu n) vacuumCovariance) ∈
      qsiDiscrepancyValues mu n a b c V N M :=
    ⟨qsiCoherentVector mu n, vacuumCovariance,t,t,
      qsiCoherentVector_admissible hmu hl hn,hNt,le_rfl,htM,rfl⟩
  exact (qsiCoherentLower_le_distance hmu hl hn hV a b c t).trans
    ((le_max_left _ _).trans (le_csSup (qsiDiscrepancyValues_bddAbove hmu hl hN hV a b c hD) hmem))

end Mukanov


namespace Mukanov
open MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder Matrix.Norms.L2Operator

/-- Microscopic quantum positivity gives the real diffusion cone needed by
the actual joint-law construction. No finite-time covariance is postulated. -/
theorem qsi_diffusion_real_posSemidef {a b c : ℝ}
    (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef) :
    (qsiDiffusionMatrix a b c).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (qsiDiffusionMatrix_isSymm a b c), ?_⟩
  intro x
  have h := hCP.dotProduct_mulVec_nonneg (fun i => (x i : ℂ))
  have hr := (Complex.nonneg_iff.mp h).1
  simpa [qsiInfinitesimalCP, complexify2, Mat2.omega, Mat2.ofEntries,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hr

/-- The source stationary normalization is strictly positive, derived from
finite-time CP, actual relaxation and stationary uncertainty. -/
theorem qsiStationaryFieldVariance_pos {mu a b c : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2)
    (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef) :
    0 < qsiStationaryFieldVariance mu a b c := by
  have hc := quantumCovariance_real_posSemidef (qsiStationary_uncertainty hmu hl hCP)
  have hd := qsi_stationary_det_strict hmu hl hCP
  have h0 := hc.diag_nonneg (i := (0 : Quad))
  have hs := (Matrix.isHermitian_iff_isSymm.mp hc.isHermitian).apply 0 1
  have hpos : 0 < qsiStationaryCovariance mu a b c 0 0 := by
    rw [Matrix.det_fin_two, hs] at hd
    by_contra hn
    have hz : qsiStationaryCovariance mu a b c 0 0 = 0 := le_antisymm (le_of_not_gt hn) h0
    rw [hz, zero_mul] at hd
    nlinarith [sq_nonneg (qsiStationaryCovariance mu a b c 0 1)]
  exact mul_pos hmu hpos

/-- No free normalization or covariance-positivity premise remains in this
source accuracy result. The inputs are microscopic diffusion and endpoint data. -/
theorem qsi_stationary_accuracy_from_endpoints {mu n N M eta a b c : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (hn : 0 ≤ n) (hN : N ∈ Icc 0 M) (he : 0 ≤ eta)
    (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef)
    (hleft : qsiActualSlowUpperSq mu n a b c (qsiStationaryFieldVariance mu a b c) N ≤ eta^2)
    (hright : qsiActualSlowUpperSq mu n a b c (qsiStationaryFieldVariance mu a b c) M ≤ eta^2) :
    qsiTrueDiscrepancy mu n a b c (qsiStationaryFieldVariance mu a b c) N M ≤ eta ∧
      qsiSourceAccuracyTime mu n a b c (qsiStationaryFieldVariance mu a b c) M eta ≤ ENNReal.ofReal N := by
  have hV := qsiStationaryFieldVariance_pos hmu hl hCP
  rw [qsiActualSlowUpperSq_eq hmu hl hV.ne'] at hleft hright
  exact qsi_source_accuracy_from_endpoints hmu hl hn hN hV he a b c
    (qsi_diffusion_real_posSemidef hCP) hleft hright

/-- Normalized complex shell modes connect the constructed probability law
and its accuracy certificate directly to the existing microscopic bridge.
The special-function proof of the displayed Wronskian is still a separate task. -/
theorem qsi_shell_accuracy_from_endpoints {mu n N M eta : ℝ} {phi pi : ℂ}
    (hmu : 0 < mu) (hl : mu < 3/2) (hn : 0 ≤ n) (hN : N ∈ Icc 0 M) (he : 0 ≤ eta)
    (hW : (star phi*pi).im^2 = (1/4 : ℝ))
    (hleft : qsiActualSlowUpperSq mu n (qsiShellQQ phi) (qsiShellQP phi pi) (qsiShellPP pi)
      (qsiStationaryFieldVariance mu (qsiShellQQ phi) (qsiShellQP phi pi) (qsiShellPP pi)) N ≤ eta^2)
    (hright : qsiActualSlowUpperSq mu n (qsiShellQQ phi) (qsiShellQP phi pi) (qsiShellPP pi)
      (qsiStationaryFieldVariance mu (qsiShellQQ phi) (qsiShellQP phi pi) (qsiShellPP pi)) M ≤ eta^2) :
    qsiTrueDiscrepancy mu n (qsiShellQQ phi) (qsiShellQP phi pi) (qsiShellPP pi)
      (qsiStationaryFieldVariance mu (qsiShellQQ phi) (qsiShellQP phi pi) (qsiShellPP pi)) N M ≤ eta ∧
    qsiSourceAccuracyTime mu n (qsiShellQQ phi) (qsiShellQP phi pi) (qsiShellPP pi)
      (qsiStationaryFieldVariance mu (qsiShellQQ phi) (qsiShellQP phi pi) (qsiShellPP pi)) M eta ≤
        ENNReal.ofReal N := by
  exact qsi_stationary_accuracy_from_endpoints hmu hl hn hN he (qsiShellDiffusion_cp hW.ge) hleft hright

/-- A strict positive fixed-time witness locates the actual Gaussian zero. -/
theorem qsiEBWitness_pos_iff_before {mu a b c T t : ℝ}
    (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef)
    (hT : 0 < T) (hz : qsiEBWitness mu a b c T = 0) (ht : 0 ≤ t) :
    0 < qsiEBWitness mu a b c t ↔ t < T := by
  have hm := qsiEBWitness_strictAntiOn (mu := mu) hCP
  constructor
  · intro hp
    by_contra hn
    have hb := hm.antitoneOn hT.le ht (le_of_not_gt hn)
    rw [hz] at hb
    linarith
  · intro hlt
    have hb := hm ht hT.le hlt
    rwa [hz] at hb

/-- A strict negative fixed-time witness lies after the same Gaussian zero. -/
theorem qsiEBWitness_neg_iff_after {mu a b c T t : ℝ}
    (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef)
    (hT : 0 < T) (hz : qsiEBWitness mu a b c T = 0) (ht : 0 ≤ t) :
    qsiEBWitness mu a b c t < 0 ↔ T < t := by
  have hm := qsiEBWitness_strictAntiOn (mu := mu) hCP
  constructor
  · intro hp
    by_contra hn
    have hb := hm.antitoneOn ht hT.le (le_of_not_gt hn)
    rw [hz] at hb
    linarith
  · intro hlt
    have hb := hm hT.le ht hlt
    rwa [hz] at hb

/-- The fixed-time reverse certificate refers to a true physical Gaussian
probe, and compares with an ENNReal onset that may equal infinity. -/
theorem qsi_fixed_reverse_certificate {mu n a b c t M eta : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (hn : 0 ≤ n) (ht : 0 ≤ t) (htM : t ≤ M)
    (he : 0 ≤ eta) (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef)
    (hw : qsiEBWitness mu a b c t < 0)
    (hfail : eta^2 < qsiCoherentLowerSq mu n (qsiStationaryFieldVariance mu a b c) t) :
    ∃ T > 0, qsiEBWitness mu a b c T = 0 ∧ T < t ∧
      ENNReal.ofReal t ≤ qsiSourceAccuracyTime mu n a b c (qsiStationaryFieldVariance mu a b c) M eta := by
  obtain ⟨T,hT,hz⟩ := qsi_gaussian_threshold_crossing hmu hl hCP
  refine ⟨T,hT,hz,(qsiEBWitness_neg_iff_after hCP hT hz ht).mp hw,?_⟩
  exact qsi_source_accuracy_lower_from_coherent hmu hl hn ht htM
    (qsiStationaryFieldVariance_pos hmu hl hCP) he a b c (qsi_diffusion_real_posSemidef hCP) hfail

/-- The four interval obligations proposed by review v12. This is an explicit
input contract, not an inhabited certificate and not a numerical proof.
The physical mu is fixed at 1/5; sigma enters only through the as-yet-to-be-
certified Hankel diffusion a,b,c. -/
structure QSIReviewFixedTimeBounds (a b c : ℝ) : Prop where
  microscopicCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef
  decreasing : qsiSlowB (1/5) a b c (qsiStationaryFieldVariance (1/5) a b c) ≤
    qsiSlowA (1/5) 1 (qsiStationaryFieldVariance (1/5) a b c)
  forwardUpper : qsiActualSlowUpperSq (1/5) 1 a b c
    (qsiStationaryFieldVariance (1/5) a b c) (1/10) ≤ (3/4)*(1/1000000)
  forwardWitness : (29/10 : ℝ) ≤ qsiEBWitness (1/5) a b c (1/10)
  reverseWitness : qsiEBWitness (1/5) a b c (3/10) ≤ -(2/5)
  reverseLower : (7/5)*(1/1000000) ≤
    qsiCoherentLowerSq (1/5) 10 (qsiStationaryFieldVariance (1/5) a b c) (3/10)

/-- Explicit rational certificate composition for the original source
clocks. No witness is evaluated at an unknown root. This theorem is conditional
on QSIReviewFixedTimeBounds; its existence for the Hankel benchmark is NOT asserted. -/
theorem qsi_review_fixed_time_orderings {a b c : ℝ} (h : QSIReviewFixedTimeBounds a b c) :
    ∃ T > 0, qsiEBWitness (1/5) a b c T = 0 ∧
      qsiSourceAccuracyTime (1/5) 1 a b c (qsiStationaryFieldVariance (1/5) a b c) 15 (1/1000) ≤
        ENNReal.ofReal (1/10 : ℝ) ∧ (1/10 : ℝ) < T ∧ T < (3/10 : ℝ) ∧
      ENNReal.ofReal (3/10 : ℝ) ≤
        qsiSourceAccuracyTime (1/5) 10 a b c (qsiStationaryFieldVariance (1/5) a b c) 15 (1/1000) := by
  have hm : (0:ℝ) < 1/5 := by norm_num
  have hl : (1/5:ℝ) < 3/2 := by norm_num
  have hV := qsiStationaryFieldVariance_pos hm hl h.microscopicCP
  have hleft : qsiActualSlowUpperSq (1/5) 1 a b c
      (qsiStationaryFieldVariance (1/5) a b c) (1/10) ≤ (1/1000 : ℝ)^2 := by
    linarith [h.forwardUpper]
  have hright : qsiActualSlowUpperSq (1/5) 1 a b c
      (qsiStationaryFieldVariance (1/5) a b c) 15 ≤ (1/1000 : ℝ)^2 := by
    rw [qsiActualSlowUpperSq_eq hm hl hV.ne'] at hleft ⊢
    have hexp : Real.exp (2*qsiLambdaFast (1/5)*15) ≤
        Real.exp (2*qsiLambdaFast (1/5)*(1/10)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [qsi_lambdaFast_neg hm hl]
    have hp := mul_le_mul_of_nonneg_left hexp (sub_nonneg.mpr h.decreasing)
    dsimp [qsiSlowA, qsiSlowB] at hp
    unfold slowUpperSq at hleft ⊢
    linarith
  have hforward := (qsi_stationary_accuracy_from_endpoints hm hl (by norm_num)
    (by constructor <;> norm_num) (by norm_num) h.microscopicCP hleft hright).2
  obtain ⟨T,hT,hz⟩ := qsi_gaussian_threshold_crossing hm hl h.microscopicCP
  refine ⟨T,hT,hz,hforward,?_,?_,?_⟩
  · apply (qsiEBWitness_pos_iff_before h.microscopicCP hT hz (by norm_num)).mp
    linarith [h.forwardWitness]
  · apply (qsiEBWitness_neg_iff_after h.microscopicCP hT hz (by norm_num)).mp
    linarith [h.reverseWitness]
  · exact qsi_source_accuracy_lower_from_coherent hm hl (by norm_num) (by norm_num)
      (by norm_num) hV (by norm_num) a b c (qsi_diffusion_real_posSemidef h.microscopicCP)
      (by linarith [h.reverseLower])

end Mukanov

namespace Mukanov
open Set
open scoped ComplexOrder Matrix.Norms.L2Operator

/-- The manuscript's continuous supremum equals the actual endpoint value,
not merely an endpoint upper estimate. No grid or attained true-error maximum
is assumed. The square root also covers the constant coefficient case. -/
theorem qsiSlowUpper_sup_eq_endpoint {lam a b N M : ℝ}
    (hlam : lam < 0) (hNM : N ≤ M) :
    sSup (qsiSlowUpper lam a b '' Icc N M) =
      Real.sqrt (max (slowUpperSq lam a b N) (slowUpperSq lam a b M)) := by
  have hb : BddAbove (qsiSlowUpper lam a b '' Icc N M) :=
    isCompact_Icc.bddAbove_image (qsiSlowUpper_continuous lam a b).continuousOn
  have hn : (qsiSlowUpper lam a b '' Icc N M).Nonempty :=
    ⟨_,N,⟨le_rfl,hNM⟩,rfl⟩
  apply le_antisymm
  · apply csSup_le hn
    rintro x ⟨t,ht,rfl⟩
    exact Real.sqrt_le_sqrt (slowUpperSq_le_endpointMax hlam hNM ht.1 ht.2)
  · rcases le_total (slowUpperSq lam a b N) (slowUpperSq lam a b M) with h | h
    · rw [max_eq_right h]
      exact le_csSup hb ⟨M,⟨hNM,le_rfl⟩,rfl⟩
    · rw [max_eq_left h]
      exact le_csSup hb ⟨N,⟨le_rfl,hNM⟩,rfl⟩

/-- The two genuine source suprema satisfy Delta_S <= barDelta_S with the
paper's definitions, including all Gaussian energy inputs and u=v. -/
theorem qsi_true_discrepancy_le_source_sup {mu n N M a b c : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (hn : 0 ≤ n) (hN : 0 ≤ N) (hNM : N ≤ M)
    (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef) :
    qsiTrueDiscrepancy mu n a b c (qsiStationaryFieldVariance mu a b c) N M ≤
      sSup (qsiSlowUpper (qsiLambdaFast mu)
        (qsiSlowA mu n (qsiStationaryFieldVariance mu a b c))
        (qsiSlowB mu a b c (qsiStationaryFieldVariance mu a b c)) '' Icc N M) := by
  rw [qsiSlowUpper_sup_eq_endpoint (qsi_lambdaFast_neg hmu hl) hNM]
  exact qsi_true_discrepancy_le_endpoint hmu hl hn hN hNM
    (qsiStationaryFieldVariance_pos hmu hl hCP) a b c (qsi_diffusion_real_posSemidef hCP)

end Mukanov


namespace Mukanov
open MeasureTheory ProbabilityTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable def qsiObservedMean (mu u h : ℝ) (d : EuclideanSpace ℝ Quad)
    (p : Quad) : EuclideanSpace ℝ Quad :=
  gaussianSelectCLM (qsiProtocolSelect p) (qsiTwoTimeMean mu u h d)
noncomputable def qsiObservedCovariance (mu u h : ℝ) (C D : Mat2) (p : Quad) : Mat2 :=
  (qsiTwoTimeCovariance mu u h C D).submatrix (qsiProtocolSelect p) (qsiProtocolSelect p)

/-- Original bivariate source laws now obey the exact Bures identity.
The coincident-time case is included because the covariances need only be PSD. -/
theorem qsi_bivariate_bures_formula (mu : ℝ) {u h : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h)
    (d : EuclideanSpace ℝ Quad) {C D : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    (wasserstein2Sq (qsiTwoTimeFieldLaw mu u h d C D 0)
      (qsiTwoTimeFieldLaw mu u h d C D 1)).toReal =
      ‖qsiObservedMean mu u h d 0-qsiObservedMean mu u h d 1‖^2+
      Matrix.trace (qsiObservedCovariance mu u h C D 0+qsiObservedCovariance mu u h C D 1-
        (2:ℝ) • CFC.sqrt (CFC.sqrt (qsiObservedCovariance mu u h C D 1)*
          qsiObservedCovariance mu u h C D 0*CFC.sqrt (qsiObservedCovariance mu u h C D 1))) := by
  have hp := qsiTwoTimeCovariance_posSemidef mu hu hh hC hD
  exact gaussian_bures_two _ _ (hp.submatrix (qsiProtocolSelect 0)) (hp.submatrix (qsiProtocolSelect 1))

/-- The computational scalar form is also proved for the actual source laws.
No square root of the generally nonsymmetric product C*D is used. -/
theorem qsi_bivariate_bures_scalar (mu : ℝ) {u h : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h)
    (d : EuclideanSpace ℝ Quad) {C D : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    (wasserstein2Sq (qsiTwoTimeFieldLaw mu u h d C D 0)
      (qsiTwoTimeFieldLaw mu u h d C D 1)).toReal =
      ‖qsiObservedMean mu u h d 0-qsiObservedMean mu u h d 1‖^2+
      Matrix.trace (qsiObservedCovariance mu u h C D 0)+
      Matrix.trace (qsiObservedCovariance mu u h C D 1)-
      2*Real.sqrt (Matrix.trace (qsiObservedCovariance mu u h C D 0*qsiObservedCovariance mu u h C D 1)+
        2*Real.sqrt (Matrix.det (qsiObservedCovariance mu u h C D 0)*
          Matrix.det (qsiObservedCovariance mu u h C D 1))) := by
  have hp := qsiTwoTimeCovariance_posSemidef mu hu hh hC hD
  exact gaussian_bures_two_scalar _ _ (hp.submatrix (qsiProtocolSelect 0)) (hp.submatrix (qsiProtocolSelect 1))

/-- Exact one-time source distance; zero covariance needs no separate limit. -/
theorem qsi_one_time_wasserstein_exact (mu t : ℝ) (d : EuclideanSpace ℝ Quad) (C D : Mat2) :
    (wasserstein2Sq (qsiExactFieldLaw mu t d C D) (qsiSlowFieldLaw mu t d C D)).toReal =
      (qsiExactFieldMean mu t d-qsiSlowFieldMean mu t d)^2+
      (Real.sqrt ((qsiOneTimeCovariance mu t C D 0 0).toNNReal : ℝ)-
        Real.sqrt ((qsiOneTimeCovariance mu t C D 1 1).toNNReal : ℝ))^2 :=
  gaussianReal_wasserstein_exact _ _ _ _

/-- The four fixed-time analytic inequalities are no longer hypotheses here:
they follow from a finite rational certificate on the normalized (s,q) box.
Identifying the actual Hankel amplitudes with this box is NOT asserted. -/
theorem qsiBoundaryFixedTimeBounds (s q : ℝ)
    (hs : RationalBound (46579622/100000) (46579623/100000) s)
    (hq : RationalBound (-10956191/1000000) (-10956190/1000000) q) :
    QSIReviewFixedTimeBounds (3*s) (3*q) (3*(q^2+1/4)/s) := by
  have hspos : 0 < s := by linarith [hs.1]
  obtain ⟨hV,hdec,hU,hW1,hW3,hL⟩ := qsiBoundaryBenchmark_enclosures s q hs hq
  refine ⟨qsiBoundaryDiffusion_cp hspos q,?_,hU,hW1,hW3,?_⟩
  · convert hdec using 1 <;> norm_num [qsiSlowA,qsiSlowB]
  · convert hL using 1 <;> norm_num [qsiCoherentLowerSq]

/-- The previously conditional clock theorem is now supplied by the verified
finite box certificate, not by four independent assumed decimal bounds. -/
theorem qsiBoundaryBox_orderings (s q : ℝ)
    (hs : RationalBound (46579622/100000) (46579623/100000) s)
    (hq : RationalBound (-10956191/1000000) (-10956190/1000000) q) :
    ∃ T > 0, qsiEBWitness (1/5) (3*s) (3*q) (3*(q^2+1/4)/s) T=0 ∧
      qsiSourceAccuracyTime (1/5) 1 (3*s) (3*q) (3*(q^2+1/4)/s)
        (qsiStationaryFieldVariance (1/5) (3*s) (3*q) (3*(q^2+1/4)/s)) 15 (1/1000) ≤
        ENNReal.ofReal (1/10 : ℝ) ∧ (1/10 : ℝ)<T ∧ T<(3/10 : ℝ) ∧
      ENNReal.ofReal (3/10 : ℝ) ≤
        qsiSourceAccuracyTime (1/5) 10 (3*s) (3*q) (3*(q^2+1/4)/s)
          (qsiStationaryFieldVariance (1/5) (3*s) (3*q) (3*(q^2+1/4)/s)) 15 (1/1000) :=
  qsi_review_fixed_time_orderings (qsiBoundaryFixedTimeBounds s q hs hq)

/-- Exact signed shell normalization plus the two amplitude enclosures feeds
the original source theorem. The hypotheses are precisely the remaining
special-function obligations, not a substitute Hankel model. -/
theorem qsiSignedShell_fixedTimeBounds {phi pi : ℂ}
    (hW : (star phi*pi).im=(-1/2:ℝ))
    (hs : RationalBound (46579622/100000) (46579623/100000) (Complex.normSq phi))
    (hq : RationalBound (-10956191/1000000) (-10956190/1000000) (star phi*pi).re) :
    QSIReviewFixedTimeBounds (qsiShellQQ phi) (qsiShellQP phi pi) (qsiShellPP pi) := by
  have h := qsiBoundaryFixedTimeBounds (Complex.normSq phi) (star phi*pi).re hs hq
  simpa only [qsiShellQQ,qsiShellQP,qsiShellPP,qsiShell_momentum_normSq hW,mul_div_assoc] using h

/-- Non-vacuity regression for the chart certificate. This rational chart
point is explicitly auxiliary; it is not labeled as the physical Hankel point. -/
theorem qsiBoundary_auxiliary_rational_instance :
    QSIReviewFixedTimeBounds (3*(93159245/200000)) (3*(-21912381/2000000))
      (3*((-21912381/2000000)^2+1/4)/(93159245/200000)) := by
  exact qsiBoundaryFixedTimeBounds _ _ (by constructor <;> norm_num) (by constructor <;> norm_num)

end Mukanov


namespace Mukanov
open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

lemma qsiTwoTimeResponse_coincident (mu u : ℝ) :
    qsiTwoTimeResponse mu u 0 = (qsiOneTimeResponse mu u).submatrix Prod.snd id := by
  ext i j
  simp [qsiTwoTimeResponse,qsiObservationTime,Matrix.submatrix_apply]

lemma qsiTwoTimeEarlyKernel_coincident (mu s : ℝ) :
    qsiTwoTimeEarlyKernel mu 0 s = (qsiOneTimeKernel mu s).submatrix Prod.snd id := by
  ext i j
  simp [qsiTwoTimeEarlyKernel,Matrix.submatrix_apply]

/-- Zero separation duplicates the same joint covariance, not two independent
samples of a Gaussian with the same marginal variance. -/
theorem qsiTwoTimeCovariance_coincident (mu u : ℝ) (C D : Mat2) :
    qsiTwoTimeCovariance mu u 0 C D =
      (qsiOneTimeCovariance mu u C D).submatrix Prod.snd Prod.snd := by
  unfold qsiTwoTimeCovariance qsiOneTimeCovariance finiteJointCovariance
  simp only [Matrix.submatrix_add,Pi.add_apply]
  rw [covariance_congruence_submatrix,
    finiteNoiseGram_submatrix D (qsiOneTimeKernel_continuous mu)]
  simp only [qsiTwoTimeResponse_coincident,qsiTwoTimeEarlyKernel_coincident]
  simp [finiteNoiseGram,qsiTwoTimeEarlyKernel_coincident]

lemma qsiTwoTimeMean_coincident (mu u : ℝ) (d : EuclideanSpace ℝ Quad) :
    qsiTwoTimeMean mu u 0 d=gaussianSelectCLM Prod.snd (qsiOneTimeMean mu u d) := by
  ext i
  simp [qsiTwoTimeMean,qsiObservationTime,gaussianSelectCLM]

/-- Equality of actual probability measures at a repeated observation time. -/
theorem qsiTwoTimeJointLaw_coincident (mu : ℝ) {u : ℝ} (hu : 0 ≤ u)
    (d : EuclideanSpace ℝ Quad) {C D : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    qsiTwoTimeJointLaw mu u 0 d C D =
      (qsiOneTimeJointLaw mu u d C D).map (gaussianSelectCLM (Prod.snd : QSIJointIndex → Quad)) := by
  rw [qsiOneTimeJointLaw,multivariateGaussian_map_select _
    (qsiOneTimeCovariance_posSemidef mu hu hC hD)]
  unfold qsiTwoTimeJointLaw
  rw [qsiTwoTimeMean_coincident,qsiTwoTimeCovariance_coincident]

lemma qsi_protocol_repeat_select (p : Quad) :
    (gaussianSelectCLM (qsiProtocolSelect p)) ∘
      (gaussianSelectCLM (Prod.snd : QSIJointIndex → Quad)) =
        diagonalObservation ∘ (fun x : EuclideanSpace ℝ Quad => x p) := by
  funext x
  ext i
  fin_cases i <;> rfl

/-- Each two-time protocol law at u=v is a diagonal push of its original
one-time law, retaining the exact singular covariance. -/
theorem qsiTwoTimeFieldLaw_coincident (mu : ℝ) {u : ℝ} (hu : 0 ≤ u)
    (d : EuclideanSpace ℝ Quad) {C D : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef)
    (p : Quad) :
    qsiTwoTimeFieldLaw mu u 0 d C D p =
      ((qsiOneTimeJointLaw mu u d C D).map (fun x : EuclideanSpace ℝ Quad => x p)).map
        diagonalObservation := by
  rw [← qsiTwoTimeJointLaw_protocol_marginal mu hu (by norm_num) d hC hD p,
    qsiTwoTimeJointLaw_coincident mu hu d hC hD,
    Measure.map_map (by fun_prop) (by fun_prop),qsi_protocol_repeat_select,
    ← Measure.map_map (by fun_prop) (by fun_prop)]

/-- Exact source squared-distance regression at coincident observations. -/
theorem qsi_two_time_wasserstein_coincident (mu : ℝ) {u : ℝ} (hu : 0 ≤ u)
    (d : EuclideanSpace ℝ Quad) {C D : Mat2} (hC : C.PosSemidef) (hD : D.PosSemidef) :
    wasserstein2Sq (qsiTwoTimeFieldLaw mu u 0 d C D 0) (qsiTwoTimeFieldLaw mu u 0 d C D 1) =
      2*wasserstein2Sq (qsiExactFieldLaw mu u d C D) (qsiSlowFieldLaw mu u d C D) := by
  rw [qsiTwoTimeFieldLaw_coincident mu hu d hC hD 0,
    qsiTwoTimeFieldLaw_coincident mu hu d hC hD 1,
    qsiOneTimeJointLaw_exact_marginal mu hu d hC hD,
    qsiOneTimeJointLaw_slow_marginal mu hu d hC hD,wasserstein2Sq_diagonal]

/-- The source factors sqrt(2*V) and sqrt(V) give D2(u,u)=D1(u),
not an artificial divergence at singular two-time covariance. -/
theorem qsi_normalized_distances_coincident (mu a b c : ℝ) {u V : ℝ}
    (hu : 0 ≤ u) (hV : 0 < V) (d : EuclideanSpace ℝ Quad) {C : Mat2}
    (hC : C.PosSemidef) (hD : (qsiDiffusionMatrix a b c).PosSemidef) :
    qsiTwoTimeDistance mu a b c V u u d C = qsiOneTimeDistance mu a b c V u d C := by
  unfold qsiTwoTimeDistance qsiOneTimeDistance
  rw [sub_self,qsi_two_time_wasserstein_coincident mu hu d hC hD,ENNReal.toReal_mul]
  norm_num only [ENNReal.toReal_ofNat]
  congr 1
  field_simp

end Mukanov


namespace Mukanov
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operator acts between genuine Euclidean spaces; a matrix function
space sup norm is not substituted for the source spectral norm. -/
def observationMatrixCLM (A : Matrix ι Quad ℝ) :
    EuclideanSpace ℝ Quad →L[ℝ] EuclideanSpace ℝ ι where
  toFun d := WithLp.toLp 2 (A.mulVec d)
  map_add' d e := by simp [Matrix.mulVec_add]
  map_smul' r d := by simp [Matrix.mulVec_smul]
  cont := by fun_prop

lemma observationMatrixCLM_apply (A : Matrix ι Quad ℝ) (d : EuclideanSpace ℝ Quad) (i : ι) :
    observationMatrixCLM A d i = ∑ k, A i k*d k := rfl

lemma observationMatrixCLM_sq_le (A : Matrix ι Quad ℝ) (d : EuclideanSpace ℝ Quad) :
    ‖observationMatrixCLM A d‖^2 ≤ ‖observationMatrixCLM A‖^2*‖d‖^2 := by
  have h := (observationMatrixCLM A).le_opNorm d
  have hs := mul_self_le_mul_self (norm_nonneg _) h
  simpa only [← pow_two,mul_pow] using hs

lemma observationMatrix_gram_trace (A : Matrix ι Quad ℝ) (B : Mat2) :
    Matrix.trace (A*(B*Matrix.transpose B)*Matrix.transpose A) =
      ∑ k : Quad, ‖observationMatrixCLM A (WithLp.toLp 2 (fun j => B j k))‖^2 := by
  simp only [Matrix.trace,Matrix.diag_apply,PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs,
    observationMatrixCLM_apply,Matrix.mul_apply,Matrix.transpose_apply]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fin.sum_univ_two]
  ring

lemma observationMatrix_input_trace (B : Mat2) :
    Matrix.trace (B*Matrix.transpose B) =
      ∑ k : Quad, ‖(WithLp.toLp 2 (fun j => B j k) : EuclideanSpace ℝ Quad)‖^2 := by
  simp [Matrix.trace,Matrix.mul_apply,Matrix.transpose_apply,PiLp.norm_sq_eq_of_L2,
    Real.norm_eq_abs,sq_abs,Fin.sum_univ_two]
  ring

/-- Exact source operator-norm energy bound; the Frobenius bound is not used
in its place. This covers all PSD inputs, including singular covariance. -/
theorem observationMatrix_covariance_energy (A : Matrix ι Quad ℝ)
    {C : Mat2} (hC : C.PosSemidef) (d : EuclideanSpace ℝ Quad) :
    Matrix.trace (A*C*Matrix.transpose A)+‖observationMatrixCLM A d‖^2 ≤
      ‖observationMatrixCLM A‖^2*(Matrix.trace C+‖d‖^2) := by
  let B := CFC.sqrt C
  have hB : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)
  have hBt : Matrix.transpose B=B := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.isHermitian.eq
  have hBB : B*Matrix.transpose B=C := by
    rw [hBt]
    exact CFC.sqrt_mul_sqrt_self C hC.nonneg
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun k _ =>
    observationMatrixCLM_sq_le A (WithLp.toLp 2 (fun j => B j k)))
  rw [← Finset.mul_sum,← observationMatrix_gram_trace,← observationMatrix_input_trace,hBB] at hsum
  have hmean := observationMatrixCLM_sq_le A d
  nlinarith

/-- The manuscript Gaussian energy set implies the same bound with 2n+1. -/
theorem observationMatrix_admissible_energy (A : Matrix ι Quad ℝ) {n : ℝ}
    {C : Mat2} {d : EuclideanSpace ℝ Quad} (hin : QSIInputAdmissible n d C) :
    Matrix.trace (A*C*Matrix.transpose A)+‖observationMatrixCLM A d‖^2 ≤
      (2*n+1)*‖observationMatrixCLM A‖^2 := by
  have h := observationMatrix_covariance_energy A (quantumCovariance_real_posSemidef hin.1) d
  have hb := mul_le_mul_of_nonneg_left hin.2 (sq_nonneg ‖observationMatrixCLM A‖)
  nlinarith

/-- Separate Frobenius upper bound, not an equality for leading/matched
protocol response matrices. -/
theorem observationMatrixCLM_le_row_sum (A : Matrix ι Quad ℝ) :
    ‖observationMatrixCLM A‖^2 ≤
      ∑ i, ‖(WithLp.toLp 2 (A i) : EuclideanSpace ℝ Quad)‖^2 := by
  let R := ∑ i, ‖(WithLp.toLp 2 (A i) : EuclideanSpace ℝ Quad)‖^2
  have hn : 0 ≤ R := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hb : ‖observationMatrixCLM A‖ ≤ Real.sqrt R := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg R)
    intro d
    have hsq : ‖observationMatrixCLM A d‖^2 ≤ R*‖d‖^2 := by
      simp only [PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs,observationMatrixCLM_apply]
      change (∑ i, (∑ j, A i j*d j)^2) ≤ R*(∑ j, d j^2)
      unfold R
      simp only [PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs,Finset.sum_mul]
      exact Finset.sum_le_sum (fun i _ => by
        simpa only [Finset.sum_mul] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) d)
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg R) (norm_nonneg d))).mp
    rw [mul_pow,Real.sq_sqrt hn]
    exact hsq
  have hr := Real.sq_sqrt hn
  nlinarith [norm_nonneg (observationMatrixCLM A)]

end Mukanov


namespace Mukanov
open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

abbrev ComparisonIndex (ι : Type*) := ι × Quad
def comparisonSelect (p : Quad) (i : ι) : ComparisonIndex ι := (i,p)

def comparisonResponse (R : Matrix (ComparisonIndex ι) Quad ℝ) : Matrix ι Quad ℝ :=
  fun i j => R (i,0) j-R (i,1) j

noncomputable def comparisonCovariance (R : Matrix (ComparisonIndex ι) Quad ℝ)
    (C : Mat2) (N : Matrix (ComparisonIndex ι) (ComparisonIndex ι) ℝ) :=
  R*C*Matrix.transpose R+N

noncomputable def comparisonNoiseCost (N : Matrix (ComparisonIndex ι) (ComparisonIndex ι) ℝ) : ℝ :=
  ∑ i, (N (i,0) (i,0)+N (i,1) (i,1)-N (i,0) (i,1)-N (i,1) (i,0))

noncomputable def finiteObservationLaw (R : Matrix (ComparisonIndex ι) Quad ℝ)
    (d : EuclideanSpace ℝ Quad) (C : Mat2)
    (N : Matrix (ComparisonIndex ι) (ComparisonIndex ι) ℝ) (p : Quad) :
    Measure (EuclideanSpace ℝ ι) :=
  multivariateGaussian (gaussianSelectCLM (comparisonSelect p) (observationMatrixCLM R d))
    ((comparisonCovariance R C N).submatrix (comparisonSelect p) (comparisonSelect p))

lemma comparisonCovariance_posSemidef (R : Matrix (ComparisonIndex ι) Quad ℝ)
    {C : Mat2} {N : Matrix (ComparisonIndex ι) (ComparisonIndex ι) ℝ}
    (hC : C.PosSemidef) (hN : N.PosSemidef) : (comparisonCovariance R C N).PosSemidef := by
  apply Matrix.PosSemidef.add _ hN
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.mul_mul_conjTranspose_same R

lemma comparisonNoiseCost_eq (N : Matrix (ComparisonIndex ι) (ComparisonIndex ι) ℝ)
    (hN : N.PosSemidef) :
    comparisonNoiseCost N = ∑ i, (N (i,0) (i,0)+N (i,1) (i,1)-2*N (i,0) (i,1)) := by
  apply Finset.sum_congr rfl
  intro i _
  have h := (Matrix.isHermitian_iff_isSymm.mp hN.isHermitian).apply (i,0) (i,1)
  rw [h]
  ring

/-- Shared covariance cost separates the original input second moment and
the actual noise difference, before any norm bound is applied. -/
lemma comparison_gaussian_cost_identity (R : Matrix (ComparisonIndex ι) Quad ℝ)
    (d : EuclideanSpace ℝ Quad) {C : Mat2} (hC : C.PosSemidef)
    {N : Matrix (ComparisonIndex ι) (ComparisonIndex ι) ℝ} (hN : N.PosSemidef) :
    (∑ i, ((observationMatrixCLM R d (i,0)-observationMatrixCLM R d (i,1))^2+
      comparisonCovariance R C N (i,0) (i,0)+comparisonCovariance R C N (i,1) (i,1)-
      2*comparisonCovariance R C N (i,0) (i,1))) =
      Matrix.trace (comparisonResponse R*C*Matrix.transpose (comparisonResponse R))+
      ‖observationMatrixCLM (comparisonResponse R) d‖^2+comparisonNoiseCost N := by
  have hc := (Matrix.isHermitian_iff_isSymm.mp hC.isHermitian).apply 0 1
  rw [comparisonNoiseCost_eq N hN]
  calc
    _ = ∑ i, ((observationMatrixCLM (comparisonResponse R) d i)^2+
      (comparisonResponse R*C*Matrix.transpose (comparisonResponse R)) i i+
      (N (i,0) (i,0)+N (i,1) (i,1)-2*N (i,0) (i,1))) := by
      apply Finset.sum_congr rfl
      intro i _
      simp [comparisonCovariance,comparisonResponse,observationMatrixCLM_apply,
        Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two,hc]
      ring
    _ = _ := by
      simp [Matrix.trace,PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs,Finset.sum_add_distrib]
      ring

/-- The finite-observation source certificate with the true spectral norm.
It covers all allowed inputs and all finite numbers of observations. -/
theorem finiteObservation_transport_upper (R : Matrix (ComparisonIndex ι) Quad ℝ)
    {n : ℝ} {d : EuclideanSpace ℝ Quad} {C : Mat2}
    (hin : QSIInputAdmissible n d C)
    {N : Matrix (ComparisonIndex ι) (ComparisonIndex ι) ℝ} (hN : N.PosSemidef) :
    (wasserstein2Sq (finiteObservationLaw R d C N 0) (finiteObservationLaw R d C N 1)).toReal ≤
      (2*n+1)*‖observationMatrixCLM (comparisonResponse R)‖^2+comparisonNoiseCost N := by
  have hC := quantumCovariance_real_posSemidef hin.1
  have h := gaussianSelect_transport_upper (observationMatrixCLM R d)
    (comparisonCovariance_posSemidef R hC hN) (comparisonSelect 0) (comparisonSelect 1)
  change (wasserstein2Sq (finiteObservationLaw R d C N 0) (finiteObservationLaw R d C N 1)).toReal ≤ _ at h
  simp only [comparisonSelect] at h
  rw [comparison_gaussian_cost_identity R d hC hN] at h
  have he := observationMatrix_admissible_energy (comparisonResponse R) hin
  linarith

/-- Frobenius relaxation is a separate inequality. It is not asserted to be
an equality for arbitrary leading/matched response differences. -/
theorem finiteObservation_transport_row_upper (R : Matrix (ComparisonIndex ι) Quad ℝ)
    {n : ℝ} (hn : 0 ≤ n) {d : EuclideanSpace ℝ Quad} {C : Mat2}
    (hin : QSIInputAdmissible n d C)
    {N : Matrix (ComparisonIndex ι) (ComparisonIndex ι) ℝ} (hN : N.PosSemidef) :
    (wasserstein2Sq (finiteObservationLaw R d C N 0) (finiteObservationLaw R d C N 1)).toReal ≤
      (2*n+1)*(∑ i, ‖(WithLp.toLp 2 (comparisonResponse R i) : EuclideanSpace ℝ Quad)‖^2)+
        comparisonNoiseCost N := by
  have h := finiteObservation_transport_upper R hin hN
  have he := mul_le_mul_of_nonneg_left (observationMatrixCLM_le_row_sum (comparisonResponse R))
    (show (0:ℝ) ≤ 2*n+1 by positivity)
  linarith

end Mukanov

namespace Mukanov
open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

noncomputable def finiteObservationJointLaw (R : Matrix (ComparisonIndex ι) Quad ℝ)
    (d : EuclideanSpace ℝ Quad) (C : Mat2)
    (N : Matrix (ComparisonIndex ι) (ComparisonIndex ι) ℝ) :=
  multivariateGaussian (observationMatrixCLM R d) (comparisonCovariance R C N)

/-- Both finite laws are literal coordinate marginals of one and the same
2J-dimensional shared Gaussian measure. -/
theorem finiteObservationJointLaw_marginal (R : Matrix (ComparisonIndex ι) Quad ℝ)
    (d : EuclideanSpace ℝ Quad) {C : Mat2}
    {N : Matrix (ComparisonIndex ι) (ComparisonIndex ι) ℝ}
    (hC : C.PosSemidef) (hN : N.PosSemidef) (p : Quad) :
    (finiteObservationJointLaw R d C N).map (gaussianSelectCLM (comparisonSelect p)) =
      finiteObservationLaw R d C N p :=
  multivariateGaussian_map_select _ (comparisonCovariance_posSemidef R hC hN) _

end Mukanov


namespace Mukanov
open MeasureTheory Set
open scoped Matrix.Norms.L2Operator

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ]

/-- Coordinate restriction commutes with the actual Gram integral under
integrability, without imposing continuity on truncated observation kernels. -/
theorem finiteNoiseGram_submatrix_integrable (D : Mat2) (K : ℝ → Matrix ι Quad ℝ)
    (T : ℝ) (hK : IntervalIntegrable (fun s => K s*D*Matrix.transpose (K s)) volume 0 T)
    (sel : κ → ι) :
    (finiteNoiseGram D K T).submatrix sel sel =
      finiteNoiseGram D (fun s => (K s).submatrix sel id) T := by
  have h := (finiteMatrixSubmatrixCLM sel).intervalIntegral_comp_comm (μ := volume) hK
  calc
    _ = ∫ s in (0:ℝ)..T, (K s*D*Matrix.transpose (K s)).submatrix sel sel := by
      simpa only [finiteNoiseGram,finiteMatrixSubmatrixCLM_apply] using h.symm
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro s _
      exact covariance_congruence_submatrix (K s) D sel

/-- A causal observation kernel has a genuine finite-time cutoff. No
continuity across the cutoff is assumed or required. -/
noncomputable def causalObservationKernel (H : ι → ℝ → Quad → ℝ) (times : ι → ℝ)
    (s : ℝ) : Matrix ι Quad ℝ :=
  fun i a => if s ≤ times i then H i (times i-s) a else 0

noncomputable def causalGramEntry (D : Mat2) (H : ι → ℝ → Quad → ℝ)
    (times : ι → ℝ) (i j : ι) (s : ℝ) : ℝ :=
  ∑ a, ∑ b, H i (times i-s) a * D a b * H j (times j-s) b

lemma causalGramEntry_continuous (D : Mat2) (H : ι → ℝ → Quad → ℝ)
    (hH : ∀ i, Continuous (H i)) (times : ι → ℝ) (i j : ι) :
    Continuous (causalGramEntry D H times i j) := by
  have hi := hH i
  have hj := hH j
  unfold causalGramEntry
  fun_prop

lemma causalObservationKernel_measurable (H : ι → ℝ → Quad → ℝ)
    (hH : ∀ i, Continuous (H i)) (times : ι → ℝ) :
    Measurable (fun s i a => causalObservationKernel H times s i a) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro a
  have hi := hH i
  exact Measurable.ite measurableSet_Iic (by fun_prop) measurable_const

lemma causalObservation_gram_entry (D : Mat2) (H : ι → ℝ → Quad → ℝ) (times : ι → ℝ)
    (i j : ι) (s : ℝ) :
    (causalObservationKernel H times s*D*Matrix.transpose (causalObservationKernel H times s)) i j =
      (Iic (min (times i) (times j))).indicator (causalGramEntry D H times i j) s := by
  by_cases hi : s ≤ times i <;> by_cases hj : s ≤ times j <;>
    simp [causalObservationKernel,causalGramEntry,Matrix.mul_apply,Matrix.transpose_apply,
      Finset.sum_mul,hi,hj,Set.indicator,le_min_iff,mul_assoc] <;> ring

lemma continuous_indicator_intervalIntegrable {E : Type*} [NormedAddCommGroup E]
    {F : ℝ → E} (hF : Continuous F) (t a b : ℝ) :
    IntervalIntegrable ((Iic t).indicator F) volume a b := by
  apply intervalIntegrable_iff.mpr
  exact (hF.intervalIntegrable a b).def'.indicator measurableSet_Iic

/-- Finite discontinuities are handled through measurable indicators and
Bochner integrability of a finite sum of matrix entries. -/
theorem causalObservation_gram_integrable (D : Mat2) (H : ι → ℝ → Quad → ℝ)
    (hH : ∀ i, Continuous (H i)) (times : ι → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun s => causalObservationKernel H times s*D*
      Matrix.transpose (causalObservationKernel H times s)) volume a b := by
  have he (s : ℝ) : causalObservationKernel H times s*D*
      Matrix.transpose (causalObservationKernel H times s) =
      ∑ i, ∑ j, (Iic (min (times i) (times j))).indicator
        (fun r => Matrix.single i j (causalGramEntry D H times i j r)) s := by
    rw [Matrix.matrix_eq_sum_single (causalObservationKernel H times s*D*
      Matrix.transpose (causalObservationKernel H times s))]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [causalObservation_gram_entry]
    by_cases h : s ≤ min (times i) (times j) <;> simp [Set.indicator,h]
  simp only [he,← Finset.sum_apply]
  apply IntervalIntegrable.sum
  intro i _
  apply IntervalIntegrable.sum
  intro j _
  have hc := causalGramEntry_continuous D H hH times i j
  have hm : Continuous (fun r => (Matrix.single i j (causalGramEntry D H times i j r) : Matrix ι ι ℝ)) := by
    apply continuous_pi
    intro k
    apply continuous_pi
    intro l
    by_cases hh : i=k ∧ j=l
    · obtain ⟨rfl,rfl⟩ := hh
      simpa only [Matrix.single_apply_same] using hc
    · simp [Matrix.single,Matrix.of_apply,hh]
      exact continuous_const
  exact continuous_indicator_intervalIntegrable hm (min (times i) (times j)) a b

noncomputable def causalNoiseCovariance (D : Mat2) (H : ι → ℝ → Quad → ℝ)
    (times : ι → ℝ) (T : ℝ) : Matrix ι ι ℝ :=
  finiteNoiseGram D (causalObservationKernel H times) T

theorem causalNoiseCovariance_posSemidef {D : Mat2} (hD : D.PosSemidef)
    (H : ι → ℝ → Quad → ℝ) (times : ι → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (causalNoiseCovariance D H times T).PosSemidef := finiteNoiseGram_posSemidef hD _ hT

/-- Each cross covariance is the continuous shared-history integral up to
the earlier observation; neither time order nor distinctness is assumed. -/
theorem causalNoiseCovariance_entry (D : Mat2) (H : ι → ℝ → Quad → ℝ)
    (hH : ∀ i, Continuous (H i)) (times : ι → ℝ) {T : ℝ}
    (ht : ∀ i, times i ∈ Icc 0 T) (i j : ι) :
    causalNoiseCovariance D H times T i j =
      ∫ s in (0:ℝ)..min (times i) (times j), causalGramEntry D H times i j s := by
  have h := (finiteMatrixEntryCLM i j).intervalIntegral_comp_comm (μ := volume)
    (causalObservation_gram_integrable D H hH times 0 T)
  have h' : causalNoiseCovariance D H times T i j =
      ∫ s in (0:ℝ)..T, (causalObservationKernel H times s*D*
        Matrix.transpose (causalObservationKernel H times s)) i j := by
    exact h.symm
  rw [h']
  simp only [causalObservation_gram_entry]
  exact intervalIntegral.integral_indicator ⟨le_min (ht i).1 (ht j).1,
    (min_le_left _ _).trans (ht i).2⟩

/-- Deleting, permuting, or repeating coordinates preserves the exact joint
noise covariance. A selector need not be injective. -/
theorem causalNoiseCovariance_select (D : Mat2) (H : ι → ℝ → Quad → ℝ)
    (hH : ∀ i, Continuous (H i)) (times : ι → ℝ) (T : ℝ) (sel : κ → ι) :
    (causalNoiseCovariance D H times T).submatrix sel sel =
      causalNoiseCovariance D (H ∘ sel) (times ∘ sel) T := by
  unfold causalNoiseCovariance
  rw [finiteNoiseGram_submatrix_integrable D _ T (causalObservation_gram_integrable D H hH times 0 T)]
  rfl

end Mukanov


namespace Mukanov
open MeasureTheory Set
open scoped Matrix.Norms.L2Operator

/-- Exactly the three reductions in the manuscript. -/
inductive QSIProtocol3 where
  | leading | matched | slow
  deriving DecidableEq, Repr

noncomputable def qsiProtocolRate (mu : ℝ) : QSIProtocol3 → ℝ
  | .leading => -mu^2/3
  | .matched => qsiLambdaSlow mu
  | .slow => qsiLambdaSlow mu

noncomputable def qsiProtocolInitialRow (mu : ℝ) : QSIProtocol3 → Quad → ℝ
  | .leading => ![1,0]
  | .matched => qsiSlowRow mu
  | .slow => qsiSlowRow mu

noncomputable def qsiProtocolNoiseRow (mu : ℝ) : QSIProtocol3 → Quad → ℝ
  | .leading => ![Real.sqrt mu,0]
  | .matched => ![Real.sqrt mu,0]
  | .slow => fun a => Real.sqrt mu*qsiEigenPInv mu 0 a

noncomputable def qsiProtocolResponse (mu : ℝ) (p : QSIProtocol3) (t : ℝ) : Quad → ℝ :=
  fun a => Real.exp (t*qsiProtocolRate mu p)*qsiProtocolInitialRow mu p a

noncomputable def qsiExactLagKernel (mu t : ℝ) : Quad → ℝ :=
  fun a => Real.sqrt mu*qsiXMatrix mu t 0 a
noncomputable def qsiReducedLagKernel (mu : ℝ) (p : QSIProtocol3) (t : ℝ) : Quad → ℝ :=
  fun a => Real.exp (t*qsiProtocolRate mu p)*qsiProtocolNoiseRow mu p a

lemma qsiExactLagKernel_continuous (mu : ℝ) : Continuous (qsiExactLagKernel mu) := by
  have h := qsiXMatrix_continuous mu
  unfold qsiExactLagKernel
  fun_prop

lemma qsiReducedLagKernel_continuous (mu : ℝ) (p : QSIProtocol3) :
    Continuous (qsiReducedLagKernel mu p) := by unfold qsiReducedLagKernel; fun_prop

@[simp] theorem qsiProtocolResponse_slow (mu t : ℝ) :
    qsiProtocolResponse mu .slow t=qsiSlowResponseRow mu t := rfl

/-- Equal initial slow projections do not imply equal noise reductions. -/
@[simp] theorem qsiProtocolResponse_matched (mu t : ℝ) :
    qsiProtocolResponse mu .matched t=qsiSlowResponseRow mu t := rfl

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ]

noncomputable def qsiFiniteResponse (mu : ℝ) (p : QSIProtocol3) (times : ι → ℝ) :
    Matrix (ComparisonIndex ι) Quad ℝ :=
  fun i a => if i.2=0 then qsiExactResponseRow mu (times i.1) a
    else qsiProtocolResponse mu p (times i.1) a

noncomputable def qsiFiniteLagKernel (mu : ℝ) (p : QSIProtocol3) :
    ComparisonIndex ι → ℝ → Quad → ℝ :=
  fun i t a => if i.2=0 then qsiExactLagKernel mu t a else qsiReducedLagKernel mu p t a

lemma qsiFiniteLagKernel_continuous (mu : ℝ) (p : QSIProtocol3) (i : ComparisonIndex ι) :
    Continuous (qsiFiniteLagKernel mu p i) := by
  unfold qsiFiniteLagKernel
  by_cases h : i.2=0
  · simp only [h,if_true]
    exact qsiExactLagKernel_continuous mu
  · simp only [h,if_false]
    exact qsiReducedLagKernel_continuous mu p

noncomputable def qsiFiniteNoise (mu : ℝ) (p : QSIProtocol3) (D : Mat2)
    (times : ι → ℝ) (T : ℝ) : Matrix (ComparisonIndex ι) (ComparisonIndex ι) ℝ :=
  causalNoiseCovariance D (qsiFiniteLagKernel mu p) (fun i => times i.1) T

noncomputable def qsiFiniteFieldLaw (mu : ℝ) (p : QSIProtocol3) (times : ι → ℝ)
    (T : ℝ) (d : EuclideanSpace ℝ Quad) (C D : Mat2) (side : Quad) :
    Measure (EuclideanSpace ℝ ι) :=
  finiteObservationLaw (qsiFiniteResponse mu p times) d C (qsiFiniteNoise mu p D times T) side

/-- The source synchronous noise difference for each of the three protocols. -/
noncomputable def qsiProtocolNoiseError (mu : ℝ) (p : QSIProtocol3) (D : Mat2) (t : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..t, ∑ a, ∑ b,
    (qsiExactLagKernel mu s a-qsiReducedLagKernel mu p s a)*D a b*
      (qsiExactLagKernel mu s b-qsiReducedLagKernel mu p s b)

lemma qsiFiniteNoise_posSemidef (mu : ℝ) (p : QSIProtocol3) {D : Mat2}
    (hD : D.PosSemidef) (times : ι → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (qsiFiniteNoise mu p D times T).PosSemidef := causalNoiseCovariance_posSemidef hD _ _ hT

/-- The actual finite shared-noise law has the source per-observation noise
cost. The causal cutoff was proved integrable, rather than called continuous. -/
theorem qsiFiniteNoise_cost (mu : ℝ) (p : QSIProtocol3) (D : Mat2)
    (times : ι → ℝ) {T : ℝ} (ht : ∀ i, times i ∈ Icc 0 T) :
    comparisonNoiseCost (qsiFiniteNoise mu p D times T) =
      ∑ i, qsiProtocolNoiseError mu p D (times i) := by
  unfold comparisonNoiseCost
  apply Finset.sum_congr rfl
  intro i _
  have hobs : ∀ j : ComparisonIndex ι, times j.1 ∈ Icc 0 T := fun j => ht j.1
  have he (a b : Quad) := causalNoiseCovariance_entry D (qsiFiniteLagKernel mu p)
    (qsiFiniteLagKernel_continuous mu p) (fun j : ComparisonIndex ι => times j.1) hobs (i,a) (i,b)
  simp only [min_self] at he
  change causalNoiseCovariance D (qsiFiniteLagKernel mu p) (fun j => times j.1) T (i,0) (i,0)+
    causalNoiseCovariance D (qsiFiniteLagKernel mu p) (fun j => times j.1) T (i,1) (i,1)-
    causalNoiseCovariance D (qsiFiniteLagKernel mu p) (fun j => times j.1) T (i,0) (i,1)-
    causalNoiseCovariance D (qsiFiniteLagKernel mu p) (fun j => times j.1) T (i,1) (i,0)=_
  rw [he 0 0,he 1 1,he 0 1,he 1 0]
  let F := fun a b : Quad => causalGramEntry D (qsiFiniteLagKernel mu p)
    (fun j : ComparisonIndex ι => times j.1) (i,a) (i,b)
  have hi (a b : Quad) : IntervalIntegrable (F a b) volume 0 (times i) :=
    (causalGramEntry_continuous D _ (qsiFiniteLagKernel_continuous mu p) _ _ _).intervalIntegrable _ _
  change (∫ s in (0:ℝ)..times i, F 0 0 s)+(∫ s in (0:ℝ)..times i, F 1 1 s)-
    (∫ s in (0:ℝ)..times i, F 0 1 s)-(∫ s in (0:ℝ)..times i, F 1 0 s)=_
  rw [← intervalIntegral.integral_add (hi 0 0) (hi 1 1),
    ← intervalIntegral.integral_sub ((hi 0 0).add (hi 1 1)) (hi 0 1),
    ← intervalIntegral.integral_sub (((hi 0 0).add (hi 1 1)).sub (hi 0 1)) (hi 1 0)]
  have heq : (∫ s in (0:ℝ)..times i, (F 0 0 s+F 1 1 s-F 0 1 s)-F 1 0 s)=
      ∫ s in (0:ℝ)..times i, ∑ a, ∑ b,
        (qsiExactLagKernel mu (times i-s) a-qsiReducedLagKernel mu p (times i-s) a)*D a b*
          (qsiExactLagKernel mu (times i-s) b-qsiReducedLagKernel mu p (times i-s) b) := by
    apply intervalIntegral.integral_congr
    intro s _
    simp [F,causalGramEntry,qsiFiniteLagKernel,Fin.sum_univ_two]
    ring
  rw [heq]
  let G := fun r : ℝ => ∑ a, ∑ b,
    (qsiExactLagKernel mu r a-qsiReducedLagKernel mu p r a)*D a b*
      (qsiExactLagKernel mu r b-qsiReducedLagKernel mu p r b)
  have hr := intervalIntegral.integral_comp_sub_left G (times i) (a := 0) (b := times i)
  simpa only [sub_self,sub_zero,G,qsiProtocolNoiseError] using hr

/-- Finite-J source certificate for leading, matched and slow protocols,
with the spectral norm before the separate row/Frobenius relaxation. -/
theorem qsi_finite_protocol_transport (mu : ℝ) (p : QSIProtocol3) (times : ι → ℝ)
    {T n : ℝ} (ht : ∀ i, times i ∈ Icc 0 T)
    {d : EuclideanSpace ℝ Quad} {C D : Mat2} (hin : QSIInputAdmissible n d C)
    (hD : D.PosSemidef) :
    (wasserstein2Sq (qsiFiniteFieldLaw mu p times T d C D 0)
      (qsiFiniteFieldLaw mu p times T d C D 1)).toReal ≤
      (2*n+1)*‖observationMatrixCLM (comparisonResponse (qsiFiniteResponse mu p times))‖^2+
        ∑ i, qsiProtocolNoiseError mu p D (times i) := by
  have hT : 0 ≤ T := (ht (Classical.arbitrary ι)).1.trans (ht (Classical.arbitrary ι)).2
  have h := finiteObservation_transport_upper (qsiFiniteResponse mu p times) hin
    (qsiFiniteNoise_posSemidef mu p hD times hT)
  rw [qsiFiniteNoise_cost mu p D times ht] at h
  exact h

/-- The weaker row-norm bound is valid for all protocols but is not declared
equal to their operator norm. -/
theorem qsi_finite_protocol_row_bound (mu : ℝ) (p : QSIProtocol3) (times : ι → ℝ)
    {T n : ℝ} (ht : ∀ i, times i ∈ Icc 0 T) (hn : 0 ≤ n)
    {d : EuclideanSpace ℝ Quad} {C D : Mat2} (hin : QSIInputAdmissible n d C)
    (hD : D.PosSemidef) :
    (wasserstein2Sq (qsiFiniteFieldLaw mu p times T d C D 0)
      (qsiFiniteFieldLaw mu p times T d C D 1)).toReal ≤
      (2*n+1)*(∑ i, ‖(WithLp.toLp 2 (comparisonResponse (qsiFiniteResponse mu p times) i) :
        EuclideanSpace ℝ Quad)‖^2)+∑ i, qsiProtocolNoiseError mu p D (times i) := by
  have hT : 0 ≤ T := (ht (Classical.arbitrary ι)).1.trans (ht (Classical.arbitrary ι)).2
  have h := finiteObservation_transport_row_upper (qsiFiniteResponse mu p times) hn hin
    (qsiFiniteNoise_posSemidef mu p hD times hT)
  rw [qsiFiniteNoise_cost mu p D times ht] at h
  exact h

end Mukanov

namespace Mukanov
open MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.L2Operator

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ]

def comparisonFamilySelect (sel : κ → ι) : ComparisonIndex κ → ComparisonIndex ι :=
  fun j => (sel j.1,j.2)

/-- All finite observation families use the same source noise, including
coordinate deletion, reordering and repetition. -/
theorem qsiFiniteNoise_select (mu : ℝ) (p : QSIProtocol3) (D : Mat2)
    (times : ι → ℝ) (T : ℝ) (sel : κ → ι) :
    (qsiFiniteNoise mu p D times T).submatrix (comparisonFamilySelect sel) (comparisonFamilySelect sel) =
      qsiFiniteNoise mu p D (times ∘ sel) T := by
  unfold qsiFiniteNoise
  rw [causalNoiseCovariance_select D _ (qsiFiniteLagKernel_continuous mu p)]
  rfl

lemma qsiFiniteResponse_select (mu : ℝ) (p : QSIProtocol3) (times : ι → ℝ) (sel : κ → ι) :
    (qsiFiniteResponse mu p times).submatrix (comparisonFamilySelect sel) id=
      qsiFiniteResponse mu p (times ∘ sel) := rfl

theorem qsiFiniteCovariance_select (mu : ℝ) (p : QSIProtocol3) (C D : Mat2)
    (times : ι → ℝ) (T : ℝ) (sel : κ → ι) :
    (comparisonCovariance (qsiFiniteResponse mu p times) C (qsiFiniteNoise mu p D times T)).submatrix
      (comparisonFamilySelect sel) (comparisonFamilySelect sel) =
    comparisonCovariance (qsiFiniteResponse mu p (times ∘ sel)) C
      (qsiFiniteNoise mu p D (times ∘ sel) T) := by
  unfold comparisonCovariance
  simp only [Matrix.submatrix_add,Pi.add_apply]
  rw [covariance_congruence_submatrix,qsiFiniteResponse_select,qsiFiniteNoise_select]

/-- Consistency is equality of the actual finite-dimensional probability
laws, not just a covariance statement. Selectors need not be injective. -/
theorem qsiFiniteFieldLaw_select (mu : ℝ) (p : QSIProtocol3) (times : ι → ℝ)
    {T : ℝ} (hT : 0 ≤ T) (d : EuclideanSpace ℝ Quad) {C D : Mat2}
    (hC : C.PosSemidef) (hD : D.PosSemidef) (side : Quad) (sel : κ → ι) :
    (qsiFiniteFieldLaw mu p times T d C D side).map (gaussianSelectCLM sel) =
      qsiFiniteFieldLaw mu p (times ∘ sel) T d C D side := by
  have hp := comparisonCovariance_posSemidef (qsiFiniteResponse mu p times) hC
    (qsiFiniteNoise_posSemidef mu p hD times hT)
  unfold qsiFiniteFieldLaw finiteObservationLaw
  rw [multivariateGaussian_map_select _ (hp.submatrix (comparisonSelect side))]
  congr 1
  have h := qsiFiniteCovariance_select mu p C D times T sel
  exact congrArg (fun A : Matrix (ComparisonIndex κ) (ComparisonIndex κ) ℝ =>
    A.submatrix (comparisonSelect side) (comparisonSelect side)) h

/-- Extending the integration horizon beyond all observations does not
change their joint law's noise covariance. -/
theorem qsiFiniteNoise_horizon (mu : ℝ) (p : QSIProtocol3) (D : Mat2) (times : ι → ℝ)
    {T U : ℝ} (hT : ∀ i, times i ∈ Icc 0 T) (hU : ∀ i, times i ∈ Icc 0 U) :
    qsiFiniteNoise mu p D times T=qsiFiniteNoise mu p D times U := by
  ext i j
  exact (causalNoiseCovariance_entry D _ (qsiFiniteLagKernel_continuous mu p)
    (fun k : ComparisonIndex ι => times k.1) (fun k => hT k.1) i j).trans
    (causalNoiseCovariance_entry D _ (qsiFiniteLagKernel_continuous mu p)
      (fun k : ComparisonIndex ι => times k.1) (fun k => hU k.1) i j).symm

theorem qsiFiniteFieldLaw_horizon (mu : ℝ) (p : QSIProtocol3) (times : ι → ℝ)
    {T U : ℝ} (hT : ∀ i, times i ∈ Icc 0 T) (hU : ∀ i, times i ∈ Icc 0 U)
    (d : EuclideanSpace ℝ Quad) (C D : Mat2) (side : Quad) :
    qsiFiniteFieldLaw mu p times T d C D side=qsiFiniteFieldLaw mu p times U d C D side := by
  unfold qsiFiniteFieldLaw
  rw [qsiFiniteNoise_horizon mu p D times hT hU]

lemma qsiProtocolNoiseDifference_slow (mu t : ℝ) (a : Quad) :
    qsiExactLagKernel mu t a-qsiReducedLagKernel mu .slow t a=qsiNoiseDifferenceRow mu t a := by
  simp [qsiExactLagKernel,qsiReducedLagKernel,qsiProtocolRate,qsiProtocolNoiseRow,
    qsiNoiseDifferenceRow]
  ring

/-- The new finite-time family specializes to the already proved physical
slow noise error, rather than introducing a second inconsistent model. -/
theorem qsiProtocolNoiseError_slow (mu a b c t : ℝ) :
    qsiProtocolNoiseError mu .slow (qsiDiffusionMatrix a b c) t=qsiSynchronousNoiseError mu a b c t := by
  unfold qsiProtocolNoiseError qsiSynchronousNoiseError
  simp only [qsiProtocolNoiseDifference_slow]

theorem qsiFiniteResponse_slow (mu : ℝ) (times : ι → ℝ) :
    comparisonResponse (qsiFiniteResponse mu .slow times)=qsiSlowErrorStack mu times := by
  ext i a
  simp [comparisonResponse,qsiFiniteResponse,qsiSlowErrorStack]

/-- Exact equality of spectral norm and sum of squared row norms is asserted
only after using the actual slow rank-one response and its maximizing probe. -/
theorem qsiSlowErrorStack_opNorm_sq {mu : ℝ} (hmu : 0 < mu) (hl : mu < 3/2) (times : ι → ℝ) :
    ‖observationMatrixCLM (qsiSlowErrorStack mu times)‖^2 =
      ∑ i, ‖(WithLp.toLp 2 (qsiSlowErrorStack mu times i) : EuclideanSpace ℝ Quad)‖^2 := by
  apply le_antisymm (observationMatrixCLM_le_row_sum _)
  let d := qsiCoherentVector mu (1/2)
  have hd : ‖d‖=1 := by simpa [d] using qsiCoherentVector_norm hmu hl (n := (1/2))
  have h := observationMatrixCLM_sq_le (qsiSlowErrorStack mu times) d
  rw [hd,one_pow,mul_one] at h
  have he : ‖observationMatrixCLM (qsiSlowErrorStack mu times) d‖^2=
      ∑ i, ‖(WithLp.toLp 2 (qsiSlowErrorStack mu times i) : EuclideanSpace ℝ Quad)‖^2 := by
    simp only [PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs,observationMatrixCLM_apply]
    apply Finset.sum_congr rfl
    intro i _
    have hc := qsi_coherent_mean_difference_sq hmu hl (by norm_num : (0:ℝ) ≤ 1/2) (times i)
    have hr := qsiSlowResponse_norm_sq hmu hl (times i)
    change (∑ a, qsiSlowErrorStack mu times i a*d a)^2=∑ a, qsiSlowErrorStack mu times i a^2
    have hm : (∑ a, qsiSlowErrorStack mu times i a*d a)=
        qsiExactFieldMean mu (times i) d-qsiSlowFieldMean mu (times i) d := by
      simp [qsiSlowErrorStack,qsiExactFieldMean,qsiSlowFieldMean,Finset.sum_sub_distrib,sub_mul]
    rw [hm]
    simp only [PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs] at hr
    change (∑ a, qsiSlowErrorStack mu times i a^2)=_ at hr
    rw [hr]
    simpa [d,PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs,Fin.sum_univ_two] using hc
  rwa [he] at h

end Mukanov

namespace Mukanov
open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

noncomputable def qsiFiniteJointLaw (mu : ℝ) (p : QSIProtocol3) (times : ι → ℝ)
    (T : ℝ) (d : EuclideanSpace ℝ Quad) (C D : Mat2) :=
  finiteObservationJointLaw (qsiFiniteResponse mu p times) d C (qsiFiniteNoise mu p D times T)

theorem qsiFiniteJointLaw_marginal (mu : ℝ) (p : QSIProtocol3) (times : ι → ℝ)
    {T : ℝ} (hT : 0 ≤ T) (d : EuclideanSpace ℝ Quad) {C D : Mat2}
    (hC : C.PosSemidef) (hD : D.PosSemidef) (side : Quad) :
    (qsiFiniteJointLaw mu p times T d C D).map (gaussianSelectCLM (comparisonSelect side)) =
      qsiFiniteFieldLaw mu p times T d C D side :=
  finiteObservationJointLaw_marginal _ d hC (qsiFiniteNoise_posSemidef mu p hD times hT) side

end Mukanov


namespace Mukanov
open MeasureTheory Set
open scoped Matrix.Norms.L2Operator

lemma qsiFiniteLagKernel_slow (mu s : ℝ) (i : QSIJointIndex) (a : Quad) :
    qsiFiniteLagKernel mu .slow i s a=qsiOneTimeKernel mu s i.2 a := by
  rcases i with ⟨j,p⟩
  fin_cases p <;> fin_cases a <;>
    simp [qsiFiniteLagKernel,qsiExactLagKernel,qsiReducedLagKernel,qsiProtocolRate,
      qsiProtocolNoiseRow,qsiOneTimeKernel,Mat2.ofEntries] <;> ring

lemma qsiCausalKernel_past (mu u h t : ℝ) (hh : 0 ≤ h) (ht : t ≤ u) :
    causalObservationKernel (qsiFiniteLagKernel mu .slow)
      (fun i : QSIJointIndex => qsiObservationTime u h i.1) t = qsiTwoTimeEarlyKernel mu h (u-t) := by
  have htv : t ≤ u+h := by linarith
  ext i a
  rcases i with ⟨j,p⟩
  fin_cases j <;> simp [causalObservationKernel,qsiObservationTime,qsiTwoTimeEarlyKernel,
    qsiFiniteLagKernel_slow,ht,htv,show u+h-t=(u-t)+h by ring]

lemma qsiCausalKernel_future (mu u h t : ℝ) (ht : u < t) (htv : t ≤ u+h) :
    causalObservationKernel (qsiFiniteLagKernel mu .slow)
      (fun i : QSIJointIndex => qsiObservationTime u h i.1) t = qsiTwoTimeLateKernel mu (u+h-t) := by
  ext i a
  rcases i with ⟨j,p⟩
  fin_cases j <;> simp [causalObservationKernel,qsiObservationTime,qsiTwoTimeLateKernel,
    qsiFiniteLagKernel_slow,not_le.mpr ht,htv]

/-- The finite-family causal integral specializes exactly to the previously
verified two-time shared-history/noise-increment construction. -/
theorem qsiFiniteNoise_slow_twoTime (mu : ℝ) {u h : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h) (D : Mat2) :
    qsiFiniteNoise mu .slow D (qsiObservationTime u h) (u+h)=qsiTwoTimeNoiseCovariance mu u h D := by
  let K := causalObservationKernel (qsiFiniteLagKernel mu .slow)
    (fun i : QSIJointIndex => qsiObservationTime u h i.1)
  let F := fun t => K t*D*Matrix.transpose (K t)
  let E := fun s => qsiTwoTimeEarlyKernel mu h s*D*Matrix.transpose (qsiTwoTimeEarlyKernel mu h s)
  let L := fun s => qsiTwoTimeLateKernel mu s*D*Matrix.transpose (qsiTwoTimeLateKernel mu s)
  have hint (a b : ℝ) : IntervalIntegrable F volume a b :=
    causalObservation_gram_integrable D _ (qsiFiniteLagKernel_continuous mu .slow) _ a b
  change (∫ t in (0:ℝ)..u+h, F t)=(∫ s in (0:ℝ)..u,E s)+(∫ s in (0:ℝ)..h,L s)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 u) (hint u (u+h))]
  congr 1
  · calc
      (∫ t in (0:ℝ)..u,F t) = ∫ t in (0:ℝ)..u,E (u-t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have htu : t ≤ u := ht.2.trans (max_le hu le_rfl)
        dsimp [F,K,E]
        rw [qsiCausalKernel_past mu u h t hh htu]
      _ = ∫ s in (0:ℝ)..u,E s := by
        simpa only [sub_self,sub_zero] using intervalIntegral.integral_comp_sub_left E u (a := 0) (b := u)
  · calc
      (∫ t in u..u+h,F t) = ∫ t in u..u+h,L (u+h-t) := by
        apply intervalIntegral.integral_congr_Ioo_of_le (by linarith : u ≤ u+h)
        intro t ht
        dsimp [F,K,L]
        rw [qsiCausalKernel_future mu u h t ht.1 ht.2.le]
      _ = ∫ s in (0:ℝ)..h,L s := by
        simpa only [sub_self,add_sub_cancel_left] using
          intervalIntegral.integral_comp_sub_left L (u+h) (a := u) (b := u+h)

lemma qsiFiniteResponse_slow_twoTime (mu u h : ℝ) :
    qsiFiniteResponse mu .slow (qsiObservationTime u h)=qsiTwoTimeResponse mu u h := by
  ext i a
  simp [qsiFiniteResponse,qsiTwoTimeResponse,qsiOneTimeResponse,qsiProtocolResponse_slow]

lemma qsiFiniteMean_slow_twoTime (mu u h : ℝ) (d : EuclideanSpace ℝ Quad) :
    observationMatrixCLM (qsiTwoTimeResponse mu u h) d=qsiTwoTimeMean mu u h d := by
  ext i
  rcases i with ⟨j,p⟩
  fin_cases p <;> simp [observationMatrixCLM_apply,qsiTwoTimeResponse,qsiOneTimeResponse,
    qsiTwoTimeMean,qsiOneTimeMean,qsiExactFieldMean,qsiSlowFieldMean]

/-- The new finite-J law is a genuine extension of the original source's
one/two-time slow law, not a second model with independently assigned covariance. -/
theorem qsiFiniteFieldLaw_slow_twoTime (mu : ℝ) {u h : ℝ} (hu : 0 ≤ u) (hh : 0 ≤ h)
    (d : EuclideanSpace ℝ Quad) (C D : Mat2) (side : Quad) :
    qsiFiniteFieldLaw mu .slow (qsiObservationTime u h) (u+h) d C D side=
      qsiTwoTimeFieldLaw mu u h d C D side := by
  unfold qsiFiniteFieldLaw finiteObservationLaw qsiTwoTimeFieldLaw
  rw [qsiFiniteNoise_slow_twoTime mu hu hh D,qsiFiniteResponse_slow_twoTime,
    qsiFiniteMean_slow_twoTime]
  unfold comparisonCovariance
  rw [← qsiTwoTimeCovariance_decomposition]
  rfl

end Mukanov


namespace Mukanov
open MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.L2Operator

noncomputable def qsiProtocolUpperSq (mu n V : ℝ) (p : QSIProtocol3) (D : Mat2) (t : ℝ) : ℝ :=
  ((2*n+1)*‖(WithLp.toLp 2 (qsiExactResponseRow mu t-qsiProtocolResponse mu p t) :
    EuclideanSpace ℝ Quad)‖^2+qsiProtocolNoiseError mu p D t)/V
noncomputable def qsiProtocolUpper (mu n V : ℝ) (p : QSIProtocol3) (D : Mat2) (t : ℝ) : ℝ :=
  Real.sqrt (qsiProtocolUpperSq mu n V p D t)

lemma qsiProtocolNoiseError_nonneg (mu : ℝ) (p : QSIProtocol3) {D : Mat2}
    (hD : D.PosSemidef) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ qsiProtocolNoiseError mu p D t := by
  unfold qsiProtocolNoiseError
  rw [intervalIntegral.integral_of_le ht]
  apply integral_nonneg
  intro s
  have h := hD.dotProduct_mulVec_nonneg (fun a => qsiExactLagKernel mu s a-qsiReducedLagKernel mu p s a)
  simpa [Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc,mul_add] using h

lemma qsiProtocolUpperSq_nonneg (mu : ℝ) (p : QSIProtocol3) {n V t : ℝ}
    (hn : 0 ≤ n) (hV : 0 < V) (ht : 0 ≤ t) {D : Mat2} (hD : D.PosSemidef) :
    0 ≤ qsiProtocolUpperSq mu n V p D t := by
  unfold qsiProtocolUpperSq
  exact div_nonneg (add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
    (qsiProtocolNoiseError_nonneg mu p hD ht)) hV.le

lemma qsiProtocolNoiseError_continuous (mu : ℝ) (p : QSIProtocol3) (D : Mat2) :
    Continuous (qsiProtocolNoiseError mu p D) := by
  have he := qsiExactLagKernel_continuous mu
  have hr := qsiReducedLagKernel_continuous mu p
  have hc : Continuous (fun s => ∑ a, ∑ b,
      (qsiExactLagKernel mu s a-qsiReducedLagKernel mu p s a)*D a b*
        (qsiExactLagKernel mu s b-qsiReducedLagKernel mu p s b)) := by fun_prop
  exact (intervalIntegral.differentiable_integral_of_continuous hc (a := 0)).continuous

lemma qsiProtocolUpper_continuous (mu n V : ℝ) (p : QSIProtocol3) (D : Mat2) :
    Continuous (qsiProtocolUpper mu n V p D) := by
  have hx := qsiXMatrix_continuous mu
  have hi := qsiProtocolNoiseError_continuous mu p D
  unfold qsiProtocolUpper qsiProtocolUpperSq qsiExactResponseRow qsiProtocolResponse
  fun_prop

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The source numerator is recovered from the actual finite-family row
bound for every one of the three protocols. -/
theorem qsi_finite_protocol_sum_upper (mu : ℝ) (p : QSIProtocol3) (times : ι → ℝ)
    {T n V : ℝ} (ht : ∀ i, times i ∈ Icc 0 T) (hn : 0 ≤ n) (hV : 0 < V)
    {d : EuclideanSpace ℝ Quad} {C D : Mat2} (hin : QSIInputAdmissible n d C)
    (hD : D.PosSemidef) :
    (wasserstein2Sq (qsiFiniteFieldLaw mu p times T d C D 0)
      (qsiFiniteFieldLaw mu p times T d C D 1)).toReal ≤
      ∑ i, V*(qsiProtocolUpper mu n V p D (times i))^2 := by
  have h := qsi_finite_protocol_row_bound mu p times ht hn hin hD
  have he : (2*n+1)*(∑ i, ‖(WithLp.toLp 2 (comparisonResponse (qsiFiniteResponse mu p times) i) :
      EuclideanSpace ℝ Quad)‖^2)+∑ i, qsiProtocolNoiseError mu p D (times i) =
      ∑ i, V*(qsiProtocolUpper mu n V p D (times i))^2 := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold qsiProtocolUpper
    rw [Real.sq_sqrt (qsiProtocolUpperSq_nonneg mu p hn hV (ht i).1 hD)]
    have hr : comparisonResponse (qsiFiniteResponse mu p times) i=
        qsiExactResponseRow mu (times i)-qsiProtocolResponse mu p (times i) := by
      ext a
      simp [comparisonResponse,qsiFiniteResponse]
    rw [hr]
    unfold qsiProtocolUpperSq
    field_simp
  rwa [he] at h

/-- The paper's unnormalized sqrt(J) continuous-window bound. It concerns
finite-dimensional laws only and makes no claim of path-space convergence. -/
theorem qsi_finite_protocol_window_bound (mu : ℝ) (p : QSIProtocol3) (times : ι → ℝ)
    {N M n V : ℝ} (hN : 0 ≤ N) (hNM : N ≤ M) (ht : ∀ i, times i ∈ Icc N M)
    (hn : 0 ≤ n) (hV : 0 < V) {d : EuclideanSpace ℝ Quad} {C D : Mat2}
    (hin : QSIInputAdmissible n d C) (hD : D.PosSemidef) :
    Real.sqrt ((wasserstein2Sq (qsiFiniteFieldLaw mu p times M d C D 0)
      (qsiFiniteFieldLaw mu p times M d C D 1)).toReal) ≤
      Real.sqrt ((Fintype.card ι : ℝ)*V)*sSup (qsiProtocolUpper mu n V p D '' Icc N M) := by
  let K := sSup (qsiProtocolUpper mu n V p D '' Icc N M)
  have hb : BddAbove (qsiProtocolUpper mu n V p D '' Icc N M) :=
    isCompact_Icc.bddAbove_image (qsiProtocolUpper_continuous mu n V p D).continuousOn
  have hK : 0 ≤ K := (Real.sqrt_nonneg _).trans
    (le_csSup hb ⟨N,⟨le_rfl,hNM⟩,rfl⟩)
  have hi (i : ι) : qsiProtocolUpper mu n V p D (times i) ≤ K := le_csSup hb ⟨times i,ht i,rfl⟩
  have hsq (i : ι) : (qsiProtocolUpper mu n V p D (times i))^2 ≤ K^2 := by
    have hp : 0 ≤ qsiProtocolUpper mu n V p D (times i) := Real.sqrt_nonneg _
    nlinarith [hi i]
  have hs := qsi_finite_protocol_sum_upper mu p times
    (fun i => ⟨hN.trans (ht i).1,(ht i).2⟩) hn hV hin hD
  have hm := Finset.sum_le_sum (s := Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left (hsq i) hV.le)
  have hm' : (∑ i, V*(qsiProtocolUpper mu n V p D (times i))^2) ≤ (Fintype.card ι : ℝ)*V*K^2 := by
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc] using hm
  have h := Real.sqrt_le_sqrt (hs.trans hm')
  rw [Real.sqrt_mul (by positivity : 0 ≤ (Fintype.card ι : ℝ)*V),Real.sqrt_sq hK] at h
  exact h

end Mukanov

namespace Mukanov
open MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The finite-time source bound uses the same derived physical stationary
normalization as the original one/two-time accuracy theorem. -/
theorem qsi_finite_stationary_window_bound {mu a b c : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2)
    (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef)
    (p : QSIProtocol3) (times : ι → ℝ) {N M n : ℝ}
    (hN : 0 ≤ N) (hNM : N ≤ M) (ht : ∀ i, times i ∈ Icc N M) (hn : 0 ≤ n)
    {d : EuclideanSpace ℝ Quad} {C : Mat2} (hin : QSIInputAdmissible n d C) :
    Real.sqrt ((wasserstein2Sq (qsiFiniteFieldLaw mu p times M d C (qsiDiffusionMatrix a b c) 0)
      (qsiFiniteFieldLaw mu p times M d C (qsiDiffusionMatrix a b c) 1)).toReal) ≤
      Real.sqrt ((Fintype.card ι : ℝ)*qsiStationaryFieldVariance mu a b c)*
        sSup (qsiProtocolUpper mu n (qsiStationaryFieldVariance mu a b c) p
          (qsiDiffusionMatrix a b c) '' Icc N M) :=
  qsi_finite_protocol_window_bound mu p times hN hNM ht hn
    (qsiStationaryFieldVariance_pos hmu hl hCP) hin (qsi_diffusion_real_posSemidef hCP)

end Mukanov


/-! Independent source-facing contracts. A successful build of these types
must not be interpreted as a proof of the outstanding actual Hankel inputs or
all-reference operator EB semantics. No final covariance invertibility is assumed.
-/
namespace Mukanov.PaperSpecV19
open MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-- Genuine scalar transport, including zero marginal variances. -/
def ScalarGaussianIdentity : Prop := ∀ (m n : ℝ) (v w : NNReal),
  (wasserstein2Sq (gaussianReal m v) (gaussianReal n w)).toReal =
    (m-n)^2+(Real.sqrt v-Real.sqrt w)^2

theorem scalarGaussianIdentity_checked : ScalarGaussianIdentity := gaussianReal_wasserstein_exact

def BivariateBuresIdentity : Prop := ∀ (m n : EuclideanSpace ℝ Quad) (C D : Mat2),
  C.PosSemidef → D.PosSemidef →
  (wasserstein2Sq (multivariateGaussian m C) (multivariateGaussian n D)).toReal =
    ‖m-n‖^2+Matrix.trace (C+D-(2:ℝ) • CFC.sqrt (CFC.sqrt D*C*CFC.sqrt D))

theorem bivariateBuresIdentity_checked : BivariateBuresIdentity := by
  intro m n C D hC hD
  exact gaussian_bures_two m n hC hD

/-- Duplication is tested for all scalar laws, not only nonsingular Gaussians. -/
def DiagonalTransportIdentity : Prop := ∀ μ ν : Measure ℝ,
  wasserstein2Sq (μ.map diagonalObservation) (ν.map diagonalObservation)=2*wasserstein2Sq μ ν

theorem diagonalTransportIdentity_checked : DiagonalTransportIdentity := wasserstein2Sq_diagonal

def SourceCoincidentNormalization : Prop := ∀ (mu a b c u V : ℝ)
  (d : EuclideanSpace ℝ Quad) (C : Mat2), 0 ≤ u → 0 < V → C.PosSemidef →
  (qsiDiffusionMatrix a b c).PosSemidef →
  qsiTwoTimeDistance mu a b c V u u d C=qsiOneTimeDistance mu a b c V u d C

theorem sourceCoincidentNormalization_checked : SourceCoincidentNormalization := by
  intro mu a b c u V d C hu hV hC hD
  exact qsi_normalized_distances_coincident mu a b c hu hV d hC hD

/-- The finite rational certificate supplies all six existing structure
fields on this box. Actual special-function membership remains a separate input. -/
def NormalizedBoxCertificate : Prop := ∀ s q : ℝ,
  RationalBound (46579622/100000) (46579623/100000) s →
  RationalBound (-10956191/1000000) (-10956190/1000000) q →
  QSIReviewFixedTimeBounds (3*s) (3*q) (3*(q^2+1/4)/s)

theorem normalizedBoxCertificate_checked : NormalizedBoxCertificate := qsiBoundaryFixedTimeBounds

/-- No arbitrary nearby normalized diffusion is substituted for the given
source amplitudes: signed normalization and the two actual moments are used. -/
def SignedShellCertificate : Prop := ∀ phi pi : ℂ,
  (star phi*pi).im=(-1/2:ℝ) →
  RationalBound (46579622/100000) (46579623/100000) (Complex.normSq phi) →
  RationalBound (-10956191/1000000) (-10956190/1000000) (star phi*pi).re →
  QSIReviewFixedTimeBounds (qsiShellQQ phi) (qsiShellQP phi pi) (qsiShellPP pi)

theorem signedShellCertificate_checked : SignedShellCertificate := by
  intro phi pi hW hs hq
  exact qsiSignedShell_fixedTimeBounds hW hs hq

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Arbitrary, potentially non-Gaussian original couplings are replaced by
a Gaussian with the same covariance and cost, in every finite dimension. -/
def GaussianReplacement : Prop := ∀ (m n : EuclideanSpace ℝ ι) (C D : Matrix ι ι ℝ),
  C.PosSemidef → D.PosSemidef →
  ∀ c : ProbabilityCoupling (multivariateGaussian m C) (multivariateGaussian n D),
  ∃ r : ProbabilityCoupling (multivariateGaussian m C) (multivariateGaussian n D),
    IsGaussian r.joint ∧ quadraticCouplingCost r=quadraticCouplingCost c ∧
    observationCovariance r.joint couplingObservation=observationCovariance c.joint couplingObservation

theorem gaussianReplacement_checked : GaussianReplacement (ι := ι) := by
  intro m n C D hC hD c
  exact ⟨gaussianCouplingReplacement hC hD c,inferInstance,
    gaussianCouplingReplacement_cost hC hD c,gaussianCouplingReplacement_covariance hC hD c⟩

/-- The literal stacked-operator-norm certificate covers all three source
protocols and arbitrary finite observation families, with causal noise. -/
def FiniteProtocolCertificate : Prop := ∀ (mu : ℝ) (p : QSIProtocol3) (times : ι → ℝ)
  (T n : ℝ) (d : EuclideanSpace ℝ Quad) (C D : Mat2),
  (∀ i, times i ∈ Icc 0 T) → QSIInputAdmissible n d C → D.PosSemidef →
  (wasserstein2Sq (qsiFiniteFieldLaw mu p times T d C D 0)
    (qsiFiniteFieldLaw mu p times T d C D 1)).toReal ≤
    (2*n+1)*‖observationMatrixCLM (comparisonResponse (qsiFiniteResponse mu p times))‖^2+
      ∑ i, qsiProtocolNoiseError mu p D (times i)

theorem finiteProtocolCertificate_checked : FiniteProtocolCertificate (ι := ι) := by
  intro mu p times T n d C D ht hin hD
  exact qsi_finite_protocol_transport mu p times ht hin hD

/-- The general construction preserves the old exact source two-time law,
including the boundary u=0 or h=0. -/
def SourceTwoTimeCompatibility : Prop := ∀ (mu u h : ℝ) (d : EuclideanSpace ℝ Quad)
  (C D : Mat2) (side : Quad), 0 ≤ u → 0 ≤ h →
  qsiFiniteFieldLaw mu .slow (qsiObservationTime u h) (u+h) d C D side=
    qsiTwoTimeFieldLaw mu u h d C D side

theorem sourceTwoTimeCompatibility_checked : SourceTwoTimeCompatibility := by
  intro mu u h d C D side hu hh
  exact qsiFiniteFieldLaw_slow_twoTime mu hu hh d C D side

end Mukanov.PaperSpecV19

#eval IO.println "AXIOM_AUDIT_BEGIN"
#print axioms Mukanov.qsiShell_normSq_pos_of_signed
#print axioms Mukanov.qsiShell_momentum_normSq
#print axioms Mukanov.qsiShellDiffusion_eq_boundary
#print axioms Mukanov.qsiBoundaryDiffusion_det
#print axioms Mukanov.qsiBoundaryDiffusion_real_factor
#print axioms Mukanov.qsiBoundaryDiffusion_cp_factor
#print axioms Mukanov.qsiBoundaryDiffusion_cp
#print axioms Mukanov.qsiBoundaryDiffusion_posSemidef
#print axioms Mukanov.qsiBoundaryDiffusion_lower_pp_not_cp
#print axioms Mukanov.observationCovariance_posSemidef
#print axioms Mukanov.observation_difference_cost
#print axioms Mukanov.observation_selection_cost
#print axioms Mukanov.covariance_sq_le_variance_mul
#print axioms Mukanov.gaussianReal_wasserstein_stddev_upper
#print axioms Mukanov.gaussianReal_coupling_cost_lower
#print axioms Mukanov.gaussianReal_wasserstein_stddev
#print axioms Mukanov.gaussianReal_wasserstein_exact
#print axioms Mukanov.gaussianReal_wasserstein_exact_ennreal
#print axioms Mukanov.couplingObservation_measurable
#print axioms Mukanov.gaussianCoupling_observation_memLp
#print axioms Mukanov.gaussianCoupling_mean_left
#print axioms Mukanov.gaussianCoupling_mean_right
#print axioms Mukanov.gaussianCoupling_covariance_left
#print axioms Mukanov.gaussianCoupling_covariance_right
#print axioms Mukanov.gaussianCouplingReplacement_isGaussian
#print axioms Mukanov.gaussianCouplingReplacement_covariance
#print axioms Mukanov.gaussianCouplingReplacement_cost
#print axioms Mukanov.gaussian_couplings_suffice
#print axioms Mukanov.gaussianCoupling_covariance_blocks
#print axioms Mukanov.couplingCrossCovariance_feasible
#print axioms Mukanov.gaussianCoupling_cost_crossCovariance
#print axioms Mukanov.gaussianBlockCoupling_isGaussian
#print axioms Mukanov.gaussianBlockCoupling_crossCovariance
#print axioms Mukanov.wasserstein2Sq_block_covariance_reduction
#print axioms Mukanov.rationalBound_add
#print axioms Mukanov.rationalBound_neg
#print axioms Mukanov.rationalBound_mul
#print axioms Mukanov.rationalBound_inv_pos
#print axioms Mukanov.rationalBound_exp
#print axioms Mukanov.exp_eq_half_square
#print axioms Mukanov.qsiFastVector_norm_sq_rational
#print axioms Mukanov.qsiEigenDiffusion_fast_entry
#print axioms Mukanov.qsiH_neg_form
#print axioms Mukanov.qsiBoundaryBenchmark_enclosures
#print axioms Mukanov.bures_wedge_cross
#print axioms Mukanov.bures_wedge_sq
#print axioms Mukanov.bures_gram_det_bound
#print axioms Mukanov.bures_skew_trace_identity
#print axioms Mukanov.bures_trace_square_identity
#print axioms Mukanov.bures_gram_trace_bound
#print axioms Mukanov.matrix_select_gram
#print axioms Mukanov.bures_block_gram_factor
#print axioms Mukanov.bures_cross_trace_le
#print axioms Mukanov.gaussianBlockFeasible_gram
#print axioms Mukanov.bures_sqrt_trace_two
#print axioms Mukanov.bures_fidelity_trace_sqrt
#print axioms Mukanov.bures_polar_scalar_identity
#print axioms Mukanov.buresRotation_orthogonal
#print axioms Mukanov.buresRotation_trace
#print axioms Mukanov.bures_cross_trace_attained
#print axioms Mukanov.bures_cross_trace_supremum
#print axioms Mukanov.gaussianBlock_difference_posSemidef
#print axioms Mukanov.gaussianBlock_cost_nonneg
#print axioms Mukanov.gaussian_bures_two_ennreal
#print axioms Mukanov.gaussian_bures_two_scalar
#print axioms Mukanov.gaussian_bures_two
#print axioms Mukanov.gaussian_bures_two_optimal_coupling
#print axioms Mukanov.diagonalObservation_zero
#print axioms Mukanov.diagonalObservation_one
#print axioms Mukanov.diagonalObservation_norm_sq
#print axioms Mukanov.diagonalCoupling_cost
#print axioms Mukanov.diagonal_restore_ae
#print axioms Mukanov.diagonalPullCoupling_cost
#print axioms Mukanov.wasserstein2Sq_diagonal
#print axioms Mukanov.qsi_bivariate_bures_formula
#print axioms Mukanov.qsi_bivariate_bures_scalar
#print axioms Mukanov.qsi_one_time_wasserstein_exact
#print axioms Mukanov.qsiBoundaryFixedTimeBounds
#print axioms Mukanov.qsiBoundaryBox_orderings
#print axioms Mukanov.qsiSignedShell_fixedTimeBounds
#print axioms Mukanov.qsiBoundary_auxiliary_rational_instance
#print axioms Mukanov.qsiTwoTimeResponse_coincident
#print axioms Mukanov.qsiTwoTimeEarlyKernel_coincident
#print axioms Mukanov.qsiTwoTimeCovariance_coincident
#print axioms Mukanov.qsiTwoTimeMean_coincident
#print axioms Mukanov.qsiTwoTimeJointLaw_coincident
#print axioms Mukanov.qsi_protocol_repeat_select
#print axioms Mukanov.qsiTwoTimeFieldLaw_coincident
#print axioms Mukanov.qsi_two_time_wasserstein_coincident
#print axioms Mukanov.qsi_normalized_distances_coincident
#print axioms Mukanov.observationMatrixCLM_apply
#print axioms Mukanov.observationMatrixCLM_sq_le
#print axioms Mukanov.observationMatrix_gram_trace
#print axioms Mukanov.observationMatrix_input_trace
#print axioms Mukanov.observationMatrix_covariance_energy
#print axioms Mukanov.observationMatrix_admissible_energy
#print axioms Mukanov.observationMatrixCLM_le_row_sum
#print axioms Mukanov.comparisonCovariance_posSemidef
#print axioms Mukanov.comparisonNoiseCost_eq
#print axioms Mukanov.comparison_gaussian_cost_identity
#print axioms Mukanov.finiteObservation_transport_upper
#print axioms Mukanov.finiteObservation_transport_row_upper
#print axioms Mukanov.finiteObservationJointLaw_marginal
#print axioms Mukanov.finiteNoiseGram_submatrix_integrable
#print axioms Mukanov.causalGramEntry_continuous
#print axioms Mukanov.causalObservationKernel_measurable
#print axioms Mukanov.causalObservation_gram_entry
#print axioms Mukanov.continuous_indicator_intervalIntegrable
#print axioms Mukanov.causalObservation_gram_integrable
#print axioms Mukanov.causalNoiseCovariance_posSemidef
#print axioms Mukanov.causalNoiseCovariance_entry
#print axioms Mukanov.causalNoiseCovariance_select
#print axioms Mukanov.qsiExactLagKernel_continuous
#print axioms Mukanov.qsiReducedLagKernel_continuous
#print axioms Mukanov.qsiProtocolResponse_slow
#print axioms Mukanov.qsiProtocolResponse_matched
#print axioms Mukanov.qsiFiniteLagKernel_continuous
#print axioms Mukanov.qsiFiniteNoise_posSemidef
#print axioms Mukanov.qsiFiniteNoise_cost
#print axioms Mukanov.qsi_finite_protocol_transport
#print axioms Mukanov.qsi_finite_protocol_row_bound
#print axioms Mukanov.qsiFiniteNoise_select
#print axioms Mukanov.qsiFiniteResponse_select
#print axioms Mukanov.qsiFiniteCovariance_select
#print axioms Mukanov.qsiFiniteFieldLaw_select
#print axioms Mukanov.qsiFiniteNoise_horizon
#print axioms Mukanov.qsiFiniteFieldLaw_horizon
#print axioms Mukanov.qsiProtocolNoiseDifference_slow
#print axioms Mukanov.qsiProtocolNoiseError_slow
#print axioms Mukanov.qsiFiniteResponse_slow
#print axioms Mukanov.qsiSlowErrorStack_opNorm_sq
#print axioms Mukanov.qsiFiniteJointLaw_marginal
#print axioms Mukanov.qsiFiniteLagKernel_slow
#print axioms Mukanov.qsiCausalKernel_past
#print axioms Mukanov.qsiCausalKernel_future
#print axioms Mukanov.qsiFiniteNoise_slow_twoTime
#print axioms Mukanov.qsiFiniteResponse_slow_twoTime
#print axioms Mukanov.qsiFiniteMean_slow_twoTime
#print axioms Mukanov.qsiFiniteFieldLaw_slow_twoTime
#print axioms Mukanov.qsiProtocolNoiseError_nonneg
#print axioms Mukanov.qsiProtocolUpperSq_nonneg
#print axioms Mukanov.qsiProtocolNoiseError_continuous
#print axioms Mukanov.qsiProtocolUpper_continuous
#print axioms Mukanov.qsi_finite_protocol_sum_upper
#print axioms Mukanov.qsi_finite_protocol_window_bound
#print axioms Mukanov.qsi_finite_stationary_window_bound
#print axioms Mukanov.PaperSpecV19.scalarGaussianIdentity_checked
#print axioms Mukanov.PaperSpecV19.bivariateBuresIdentity_checked
#print axioms Mukanov.PaperSpecV19.diagonalTransportIdentity_checked
#print axioms Mukanov.PaperSpecV19.sourceCoincidentNormalization_checked
#print axioms Mukanov.PaperSpecV19.normalizedBoxCertificate_checked
#print axioms Mukanov.PaperSpecV19.signedShellCertificate_checked
#print axioms Mukanov.PaperSpecV19.gaussianReplacement_checked
#print axioms Mukanov.PaperSpecV19.finiteProtocolCertificate_checked
#print axioms Mukanov.PaperSpecV19.sourceTwoTimeCompatibility_checked
#eval IO.println "AXIOM_AUDIT_END"

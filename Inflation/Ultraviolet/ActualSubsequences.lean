import Inflation.Ultraviolet.PhaseSeparation
import Inflation.Ultraviolet.ContinuousStateChannel
import Inflation.Ultraviolet.PreparationSubsequences
import Inflation.Symplectic.NormalizedLimit

namespace Inflation
open Filter Topology Set MeasureTheory
open scoped Matrix.Norms.L2Operator

lemma systemDet_neg (M : Mat4) : Matrix.det (systemBlock (-M))=Matrix.det (systemBlock M) := by
  simp [systemBlock,Matrix.det_fin_two]

lemma bsRotation4_add_sign_pi (alpha r : ℝ) (hr : r ≠ 0) :
    bsRotation4 (alpha+Real.pi*Real.sign r)= -bsRotation4 alpha := by
  rcases lt_or_gt_of_ne hr with hn | hp
  · rw [Real.sign_of_neg hn,mul_neg_one]
    simpa only [sub_eq_add_neg] using bsRotation4_sub_pi alpha
  · rw [Real.sign_of_pos hp,mul_one,bsRotation4_add_pi]

/-- Only the two-dimensional determinant is periodic along the full sequence;
the raw response matrix is not claimed to converge. -/
lemma systemDet_bs_nat_period (M : Mat4) (alpha r : ℝ) (hr : r ≠ 0) (n : ℕ) :
    Matrix.det (systemBlock (M*bsRotation4 (alpha+(n:ℝ)*Real.pi*Real.sign r)))=
      Matrix.det (systemBlock (M*bsRotation4 alpha)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : alpha+((n+1:ℕ):ℝ)*Real.pi*Real.sign r=
        (alpha+(n:ℝ)*Real.pi*Real.sign r)+Real.pi*Real.sign r := by push_cast; ring
    rw [he,bsRotation4_add_sign_pi _ _ hr,Matrix.mul_neg,systemDet_neg,ih]

lemma constant_theta_formula (d : UVKernelData) (r : ℝ)
    (hr : ∀ u,d.r u=r) {t : ℝ} (ht : 0<t) (hs : 0<d.xStar) :
    d.theta t=(r/2)*Real.log (t/d.xStar) := by
  unfold UVKernelData.theta
  simp only [hr,div_eq_mul_inv,intervalIntegral.integral_const_mul,integral_inv_of_pos hs ht]
  ring

lemma constant_theta_preparation (d : UVKernelData) (r : ℝ)
    (hr : ∀ u,d.r u=r) (hne : r ≠ 0) {x : ℝ} (hx : 0<x) (hs : 0<d.xStar)
    (phi : ℝ) (j : ℕ) :
    d.theta (preparationSubsequence x r phi j)=d.theta x+phi+(j:ℝ)*Real.pi*Real.sign r := by
  have hp : 0<preparationSubsequence x r phi j := by unfold preparationSubsequence; positivity
  rw [constant_theta_formula d r hr hp hs,constant_theta_formula d r hr hx hs]
  unfold preparationSubsequence
  rw [mul_div_assoc,Real.log_mul (ne_of_gt hx) (div_ne_zero (ne_of_gt (Real.exp_pos _)) (ne_of_gt hs)),
    Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt hs),Real.log_exp,
    Real.log_div (ne_of_gt hx) (ne_of_gt hs)]
  field_simp
  <;> ring

/-- Actual response limit on the manuscript's preparation sequence. -/
theorem constant_turn_response_subsequence {d : UVKernelData} {F W : ℝ → Mat4}
    {a r x : ℝ} (hr : ∀ u,d.r u=r) (hne : r ≠ 0) (hx : 0<x) (hs : 0<d.xStar)
    (hF : ∀ u>a,IsPaperSymplectic (F u)) (htF : Tendsto F atTop (𝓝 (1:Mat4)))
    (htail : ∀ u>a,W u=restoredFundamental d.rawFrame F u) (phi : ℝ) :
    Tendsto (fun j => flowResponse W x (preparationSubsequence x r phi j)) atTop
      (𝓝 (Matrix.det (systemBlock (W x*bsRotation4 (-d.theta x-phi))))) := by
  have ht := preparationSubsequence_tendsto_atTop (phi := phi) hx hne
  have hi := (normalized_symplectic_inverse_tendsto hF htF).comp ht
  have hc : Continuous (fun A : Mat4 => Matrix.det (systemBlock (W x*A*bsRotation4 (-d.theta x-phi)))) := by
    unfold systemBlock
    fun_prop
  have hl := (hc.tendsto (1:Mat4)).comp hi
  simp only [mul_one] at hl
  apply hl.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop a)] with j hj
  let t := preparationSubsequence x r phi j
  have hdet := preparationReducedFlow_systemDet d W F x t (htail t hj)
  change Matrix.det (systemBlock (W x*(F t)⁻¹*bsRotation4 (-d.theta x-phi)))=flowResponse W x t
  change Matrix.det (systemBlock (W x*(F t)⁻¹*bsRotation4 (-d.theta x-phi))) =
    Matrix.det (systemBlock (fundamentalFlow W x t))
  rw [← hdet]
  unfold preparationReducedFlow
  rw [bsRotation4_inv,constant_theta_preparation d r hr hne hx hs phi j]
  have hang : -(d.theta x+phi+(j:ℝ)*Real.pi*Real.sign r)=
      (-d.theta x-phi)+(j:ℝ)*Real.pi*Real.sign (-r) := by
    rw [Real.sign_neg]; ring
  rw [hang]
  exact (systemDet_bs_nat_period (W x*(F t)⁻¹) (-d.theta x-phi) (-r) (neg_ne_zero.mpr hne) j).symm

lemma systemBlock_mul_freeRotation_left (M : Mat4) (t : ℝ) :
    systemBlock (freeRotation4 t*M)=freeRotation2 t*systemBlock M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [systemBlock,freeRotation4,freeRotation2,omega4,Mat2.omega,
      Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two] <;> ring

lemma systemDet_mul_freeRotation_left (M : Mat4) (t : ℝ) :
    Matrix.det (systemBlock (freeRotation4 t*M))=Matrix.det (systemBlock M) := by
  rw [systemBlock_mul_freeRotation_left,Matrix.det_mul,freeRotation2_det,one_mul]

/-- Actual distinct response limits, not merely periodicity of an abstract orbit. -/
theorem constant_turn_response_nonlimit {d : UVKernelData} {F W : ℝ → Mat4}
    {a r x : ℝ} (hr : ∀ u,d.r u=r) (hne : r ≠ 0) (hx : 0<x) (hs : 0<d.xStar)
    (hF : ∀ u>a,IsPaperSymplectic (F u)) (htF : Tendsto F atTop (𝓝 (1:Mat4)))
    (htail : ∀ u>a,W u=restoredFundamental d.rawFrame F u)
    (hxa : a<x) (hsmall : ‖F x-1‖<(1/2:ℝ)) :
    ¬ ∃ L,Tendsto (flowResponse W x) atTop (𝓝 L) := by
  have h0 := constant_turn_response_subsequence hr hne hx hs hF htF htail 0
  have h1 := constant_turn_response_subsequence hr hne hx hs hF htF htail (Real.pi/2)
  have he (phi : ℝ) : Matrix.det (systemBlock (W x*bsRotation4 (-d.theta x-phi)))=
      Matrix.det (systemBlock (phaseOrbit (d.theta x) (F x) phi)) := by
    rw [htail x hxa]
    unfold restoredFundamental UVKernelData.rawFrame UVKernelData.freeFrame
    rw [mul_assoc,mul_assoc,systemDet_mul_freeRotation_left]
    simp only [phaseOrbit, Matrix.mul_assoc]
  rw [he] at h0 h1
  exact no_common_limit_of_two_subsequences
    (preparationSubsequence_tendsto_atTop hx hne) (preparationSubsequence_tendsto_atTop hx hne)
    h0 h1 (phaseOrbit_distinct (d.theta x) (hF x hxa) hsmall)

end Inflation

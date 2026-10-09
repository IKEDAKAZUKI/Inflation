import Mukanov.QSI.GaussianProjections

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

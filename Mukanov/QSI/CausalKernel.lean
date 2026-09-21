import Mukanov.QSI.FiniteNoiseGram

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

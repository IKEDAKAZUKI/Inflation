import Inflation.MukhanovSasaki.GeneratorDecomposition
import Inflation.Ultraviolet.ChannelPeriodicity

namespace Inflation
open Filter Topology Set MeasureTheory
open scoped Matrix.Norms.L2Operator

def msQuadratureZ : Mat2 := Mat2.ofEntries (-1) 0 0 1
def msQuadratureQ : Mat2 := Mat2.ofEntries 0 1 1 0
noncomputable def msOscillatoryQuadrature (t : ℝ) : Mat2 :=
  Real.cos (2*t) • msQuadratureZ+Real.sin (2*t) • msQuadratureQ
noncomputable def msModeTensor (r : ℝ) (H : Mat2) : Mat4 :=
  fromBlocks H ((-r/2) • H) ((-r/2) • H) H
noncomputable def msOscillatoryKernel (r t : ℝ) : Mat4 :=
  msModeTensor r (msOscillatoryQuadrature t)

/-- Exact finite-frequency formula for the actual 1/x MS coefficient. -/
theorem ms_free_interaction_decomposition (r t : ℝ) :
    (freeRotation4 t).transpose*inverseScaleMSGenerator r*freeRotation4 t =
      (r/2) • BS4.kBS4+msOscillatoryKernel r t := by
  ext i j
  rcases i with ⟨im,iq⟩; rcases j with ⟨jm,jq⟩
  fin_cases im <;> fin_cases iq <;> fin_cases jm <;> fin_cases jq <;>
    simp [freeRotation4,omega4,Mat2.omega,inverseScaleMSGenerator,fromBlocks,
      Mat2.ofEntries,BS4.kBS4,BS4.toMat4,BS4.kBS,BS4.modeMatrix,msOscillatoryKernel,
      msModeTensor,msOscillatoryQuadrature,msQuadratureZ,msQuadratureQ,
      Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,Real.cos_two_mul,
      Real.sin_two_mul] <;> nlinarith [Real.sin_sq_add_cos_sq t,
      congrArg (fun z : ℝ => r*z) (Real.sin_sq_add_cos_sq t)]

lemma freeMSGenerator_eq : freeMSGenerator = -omega4 := by
  ext i j
  rcases i with ⟨im,iq⟩; rcases j with ⟨jm,jq⟩
  fin_cases im <;> fin_cases iq <;> fin_cases jm <;> fin_cases jq <;>
    norm_num [freeMSGenerator,fromBlocks,Mat2.ofEntries,omega4,Mat2.omega]

noncomputable def msInteractionGenerator (r m2 xStar x : ℝ) : Mat4 :=
  (freeRotation4 (x-xStar)).transpose*(msGenerator x r m2-freeMSGenerator)*freeRotation4 (x-xStar)
noncomputable def msInteractionRemainder (m2 xStar x : ℝ) : Mat4 :=
  (1/x^2) • ((freeRotation4 (x-xStar)).transpose*massMSGenerator m2*freeRotation4 (x-xStar))

theorem ms_interaction_generator_exact {x : ℝ} (hx : x ≠ 0) (r m2 xStar : ℝ) :
    msInteractionGenerator r m2 xStar x = (r/(2*x)) • BS4.kBS4+
      (1/x) • msOscillatoryKernel r (x-xStar)+msInteractionRemainder m2 xStar x := by
  unfold msInteractionGenerator
  rw [msGenerator_decomposition hx]
  have he : freeMSGenerator+(1/x) • inverseScaleMSGenerator r+
      (1/x^2) • massMSGenerator m2-freeMSGenerator =
      (1/x) • inverseScaleMSGenerator r+(1/x^2) • massMSGenerator m2 := by abel
  rw [he]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  rw [ms_free_interaction_decomposition]
  simp only [smul_add,smul_smul,msInteractionRemainder]
  congr 2
  field_simp

/-- Reconstructing the raw coefficient really returns the concrete MS matrix. -/
theorem ms_raw_from_interaction (r m2 xStar x : ℝ) :
    -omega4+freeRotation4 (x-xStar)*msInteractionGenerator r m2 xStar x*
      (freeRotation4 (x-xStar)).transpose=msGenerator x r m2 := by
  have hR := mul_eq_one_comm.mp (freeRotation4_orthogonal (x-xStar))
  unfold msInteractionGenerator
  calc
    _ = -omega4+(freeRotation4 (x-xStar)*(freeRotation4 (x-xStar)).transpose)*
      (msGenerator x r m2-freeMSGenerator)*
      (freeRotation4 (x-xStar)*(freeRotation4 (x-xStar)).transpose) := by noncomm_ring
    _ = _ := by rw [hR]; simp only [one_mul,mul_one,freeMSGenerator_eq]; abel

lemma msInteractionRemainder_bound (m2 xStar x : ℝ) :
    ‖msInteractionRemainder m2 xStar x‖ ≤ ‖massMSGenerator m2‖/x^2 := by
  have hR : ‖(freeRotation4 (x-xStar)).transpose‖=1 := by
    rw [opNorm_transpose4,orthogonal4_opNorm (freeRotation4_orthogonal _)]
  have hb := covariance_congruence_norm (freeRotation4 (x-xStar)).transpose (massMSGenerator m2)
  rw [Matrix.transpose_transpose,hR] at hb
  unfold msInteractionRemainder
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (one_div_nonneg.mpr (sq_nonneg x))]
  calc
    _ ≤ (1/x^2)*‖massMSGenerator m2‖ :=
      mul_le_mul_of_nonneg_left (by simpa using hb) (one_div_nonneg.mpr (sq_nonneg x))
    _ = _ := by ring

end Inflation

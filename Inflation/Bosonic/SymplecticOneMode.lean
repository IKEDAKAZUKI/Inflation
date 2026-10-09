import Inflation.Bosonic.BogoliubovImplementer

/-! Actual one-mode symplectic implementers for every real determinant-one
matrix. The complex Bogoliubov coordinates fix the original Weyl sign and
transpose. No implementer, Gaussian state or bounded Weyl law is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic

def matrixBogoliubovNormal (M : OnePhaseMatrix) : ℂ :=
  (((M 0 0+M 1 1)/2 : ℝ):ℂ) + Complex.I*(((M 0 1-M 1 0)/2 : ℝ):ℂ)

def matrixBogoliubovAnomalous (M : OnePhaseMatrix) : ℂ :=
  (((M 1 1-M 0 0)/2 : ℝ):ℂ) - Complex.I*(((M 0 1+M 1 0)/2 : ℝ):ℂ)

lemma matrix_bogoliubov_defect (M : OnePhaseMatrix) :
    ‖matrixBogoliubovNormal M‖^2-‖matrixBogoliubovAnomalous M‖^2 = Matrix.det M := by
  rw [Complex.sq_norm, Complex.sq_norm]
  simp [Complex.normSq_apply, matrixBogoliubovNormal, matrixBogoliubovAnomalous,
    Matrix.det_fin_two]
  <;> ring

lemma matrix_bogoliubov_weyl_amplitude (M : OnePhaseMatrix) (xi : WeylSpace) :
    weylAmplitude (oneWeylPullback M xi) =
      matrixBogoliubovNormal M*weylAmplitude xi +
        matrixBogoliubovAnomalous M*star (weylAmplitude xi) := by
  apply Complex.ext <;>
    simp [weylAmplitude, oneWeylPullback, matrixBogoliubovNormal,
      matrixBogoliubovAnomalous, Fin.sum_univ_two, Complex.star_def] <;> ring

/-- A pointwise constructed Hilbert unitary on the original number-basis Fock space. -/
def symplecticOneUnitary (M : OnePhaseMatrix) (hM : Matrix.det M=1) : OneFockUnitary :=
  bogoliubovUnitary (matrixBogoliubovNormal M) (matrixBogoliubovAnomalous M)
    (by rw [matrix_bogoliubov_defect,hM])

/-- W(xi) U_M = U_M W(M^T xi), on every original Fock vector. -/
theorem symplectic_one_implements (M : OnePhaseMatrix) (hM : Matrix.det M=1) :
    ImplementsOne (symplecticOneUnitary M hM) M := by
  intro xi x
  simpa only [symplecticOneUnitary, weyl, matrix_bogoliubov_weyl_amplitude] using
    bogoliubov_unitary_amplitude (matrixBogoliubovNormal M) (matrixBogoliubovAnomalous M)
      (by rw [matrix_bogoliubov_defect,hM]) (weylAmplitude xi) x

/-- Existence is a theorem with no Hilbert implementer or Weyl premise. -/
theorem exists_original_one_mode_implementer (M : OnePhaseMatrix) (hM : Matrix.det M=1) :
    ∃ U : FockSpace ℕ ≃ₗᵢ[ℂ] FockSpace ℕ,
      ∀ (xi : WeylSpace) (x : FockSpace ℕ),
        weyl xi (U x) = U (weyl (WithLp.toLp 2 (fun j => ∑ i, xi i*M i j)) x) :=
  ⟨symplecticOneUnitary M hM, symplectic_one_implements M hM⟩

/-- Actual all-reference channel associated to the constructed symplectic unitary. -/
def symplecticOneChannel (M : OnePhaseMatrix) (hM : Matrix.det M=1) : FockChannel ℕ ℕ :=
  implementedOneChannel (symplecticOneUnitary M hM)

theorem symplectic_one_channel_weyl (M : OnePhaseMatrix) (hM : Matrix.det M=1)
    (T : FockTraceClass ℕ) (xi : WeylSpace) :
    fockTrace (((symplecticOneChannel M hM).map T).val * weyl xi) =
      fockTrace (T.val * weyl (oneWeylPullback M xi)) :=
  implemented_one_channel_weyl _ M (symplectic_one_implements M hM) T xi

end Inflation.Bosonic

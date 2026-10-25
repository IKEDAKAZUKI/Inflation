import Inflation.Bosonic.OneModeImplementation
import Inflation.Bosonic.LossAmplifierChannel

/-! Original noncommutative matrix composition returned to equality of actual
all-reference channels by the proved unrestricted characteristic injectivity. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open FockTraceClass

def oneCovarianceForm (Y : OnePhaseMatrix) (xi : WeylSpace) : ℝ := ∑ i, ∑ j, xi i * Y i j * xi j

lemma one_covariance_form_zero (xi : WeylSpace) : oneCovarianceForm 0 xi = 0 := by
  simp [oneCovarianceForm]

lemma one_covariance_form_add (Y Z : OnePhaseMatrix) (xi : WeylSpace) :
    oneCovarianceForm (Y+Z) xi = oneCovarianceForm Y xi+oneCovarianceForm Z xi := by
  simp [oneCovarianceForm, mul_add, add_mul, Finset.sum_add_distrib]

lemma one_covariance_form_scalar (y : ℝ) (xi : WeylSpace) :
    oneCovarianceForm (y • (1 : OnePhaseMatrix)) xi = y*‖xi‖^2 := by
  have hn := EuclideanSpace.real_norm_sq_eq xi
  simp only [Fin.sum_univ_two] at hn
  simp [oneCovarianceForm, Matrix.one_apply, Fin.sum_univ_two, hn]
  ; ring

lemma one_covariance_form_congruence (X Y : OnePhaseMatrix) (xi : WeylSpace) :
    oneCovarianceForm (X*Y*X.transpose) xi = oneCovarianceForm Y (oneWeylPullback X xi) := by
  simp [oneCovarianceForm, oneWeylPullback, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  ; ring

lemma one_pullback_scalar (s : ℝ) (xi : WeylSpace) :
    oneWeylPullback (s • (1 : OnePhaseMatrix)) xi = s • xi := by
  ext i
  simp [oneWeylPullback, Matrix.one_apply, mul_comm]

def ActualGaussianWeylLaw (C : FockChannel ℕ ℕ) (X Y : OnePhaseMatrix) : Prop :=
  ∀ (T : FockTraceClass ℕ) (xi : WeylSpace),
    fockTrace ((C.map T).val * weyl xi) =
      Complex.exp ((-oneCovarianceForm Y xi/2 : ℝ):ℂ) *
        fockTrace (T.val * weyl (oneWeylPullback X xi))

/-- The literal noncommutative X,Y composition, for every complex trace-class input. -/
theorem actual_gaussian_weyl_comp (C D : FockChannel ℕ ℕ) (XC YC XD YD : OnePhaseMatrix)
    (hC : ActualGaussianWeylLaw C XC YC) (hD : ActualGaussianWeylLaw D XD YD) :
    ActualGaussianWeylLaw (D.comp C) (XD*XC) (YD+XD*YC*XD.transpose) := by
  intro T xi
  change fockTrace ((D.map (C.map T)).val * weyl xi) = _
  rw [hD, hC, one_pullback_mul, ← mul_assoc, ← Complex.exp_add,
    ← Complex.ofReal_add, one_covariance_form_add, one_covariance_form_congruence]
  congr 2
  ring_nf

/-- The all-input characteristic law identifies the full reference-compatible map. -/
theorem actual_gaussian_weyl_unique (C D : FockChannel ℕ ℕ) (X Y : OnePhaseMatrix)
    (hC : ActualGaussianWeylLaw C X Y) (hD : ActualGaussianWeylLaw D X Y) : C=D := by
  apply FockChannel.eq_of_actual_weyl_action
  intro T xi
  rw [hC,hD]

lemma actual_gaussian_identity : ActualGaussianWeylLaw (FockChannel.identity ℕ) 1 0 := by
  intro T xi
  simp [FockChannel.identity, one_covariance_form_zero, one_pullback_one]

lemma implemented_unitary_gaussian_law (U : OneFockUnitary) (M : OnePhaseMatrix) (hU : ImplementsOne U M) :
    ActualGaussianWeylLaw (implementedOneChannel U) M 0 := by
  intro T xi
  rw [implemented_one_channel_weyl U M hU]
  simp [one_covariance_form_zero]

lemma canonical_loss_amplifier_gaussian_law (tau y : ℝ) (ht : 0 ≤ tau)
    (hcp : |1-tau|/2 ≤ y) :
    ActualGaussianWeylLaw (canonicalLossAmplifier tau y ht hcp)
      (Real.sqrt tau • (1 : OnePhaseMatrix)) (y • (1 : OnePhaseMatrix)) := by
  intro T xi
  rw [canonical_loss_amplifier_weyl, one_covariance_form_scalar, one_pullback_scalar]
  congr 2
  ring_nf

end Inflation.Bosonic

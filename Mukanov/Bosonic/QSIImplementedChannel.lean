import Mukanov.Bosonic.SymplecticOneMode
import Mukanov.Bosonic.GaussianWeylAction
import Mukanov.Bosonic.QSICanonicalCore

/-! Actual anisotropic QSI channels using the original X, Y and microscopic
CP matrix, with constructed Hilbert-space conjugations. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
namespace Mukanov.Bosonic
open FockTraceClass

lemma qsi_canonical_left_det (mu N : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hN : 0 < N) (hCP : (qsiInfinitesimalCP D).PosSemidef) :
    Matrix.det (positiveNoiseLeft (qsiNoise mu N D)) = 1 :=
  (qsi_positive_canonicalization mu N D hD hN hCP).2.2.1

lemma qsi_canonical_right_det (mu N : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hN : 0 < N) (hCP : (qsiInfinitesimalCP D).PosSemidef) :
    Matrix.det (positiveResponseRight (qsiXMatrix mu N) (qsiNoise mu N D)) = 1 :=
  (qsi_positive_canonicalization mu N D hD hN hCP).2.2.2.1

def qsiPositiveImplementedChannel (mu N : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hN : 0 < N) (hCP : (qsiInfinitesimalCP D).PosSemidef) : FockChannel ℕ ℕ :=
  (symplecticOneChannel (positiveNoiseLeft (qsiNoise mu N D))
    (qsi_canonical_left_det mu N D hD hN hCP)).comp
    ((qsiCanonicalCore mu N D hD hN.le hCP).comp
      (symplecticOneChannel (positiveResponseRight (qsiXMatrix mu N) (qsiNoise mu N D))
        (qsi_canonical_right_det mu N D hD hN hCP)))

lemma qsi_canonical_core_gaussian_law (mu N : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hN : 0 ≤ N) (hCP : (qsiInfinitesimalCP D).PosSemidef) :
    ActualGaussianWeylLaw (qsiCanonicalCore mu N D hD hN hCP)
      (Real.sqrt (Real.exp (-3*N)) • (1 : Mat2))
      (Real.sqrt (Matrix.det (qsiNoise mu N D)) • (1 : Mat2)) :=
  canonical_loss_amplifier_gaussian_law _ _ _ _

/-- Source X,Y are the full anisotropic matrices. -/
theorem qsi_positive_implemented_weyl (mu N : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hN : 0 < N) (hCP : (qsiInfinitesimalCP D).PosSemidef) :
    ActualGaussianWeylLaw (qsiPositiveImplementedChannel mu N D hD hN hCP)
      (qsiXMatrix mu N) (qsiNoise mu N D) := by
  let L := positiveNoiseLeft (qsiNoise mu N D)
  let R := positiveResponseRight (qsiXMatrix mu N) (qsiNoise mu N D)
  have hL := implemented_unitary_gaussian_law
    (symplecticOneUnitary L (qsi_canonical_left_det mu N D hD hN hCP)) L
    (symplectic_one_implements L (qsi_canonical_left_det mu N D hD hN hCP))
  have hR := implemented_unitary_gaussian_law
    (symplecticOneUnitary R (qsi_canonical_right_det mu N D hD hN hCP)) R
    (symplectic_one_implements R (qsi_canonical_right_det mu N D hD hN hCP))
  have hC := qsi_canonical_core_gaussian_law mu N D hD hN.le hCP
  have h := actual_gaussian_weyl_comp _ _ _ _ _ _
    (actual_gaussian_weyl_comp _ _ _ _ _ _ hR hC) hL
  obtain ⟨_,_,_,_,_,_,hX,hY⟩ := qsi_positive_canonicalization mu N D hD hN hCP
  simp only [Mat2.transpose] at hX hY
  simpa only [Mat2.transpose, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_assoc, hX, hY,
    L,R, implementedOneChannel, symplecticOneChannel, qsiPositiveImplementedChannel] using h

/-- The zero-time identity is constructed directly, with no inverse of Y(0). -/
def qsiImplementedChannel (mu N : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hN : 0 ≤ N) (hCP : (qsiInfinitesimalCP D).PosSemidef) : FockChannel ℕ ℕ :=
  if hz : N=0 then FockChannel.identity ℕ
  else qsiPositiveImplementedChannel mu N D hD (lt_of_le_of_ne hN (Ne.symm hz)) hCP

@[simp] theorem qsi_implemented_zero (mu : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hCP : (qsiInfinitesimalCP D).PosSemidef) :
    qsiImplementedChannel mu 0 D hD (by norm_num) hCP = FockChannel.identity ℕ := by
  simp [qsiImplementedChannel]

/-- Original X(N),Y(N), with unrestricted complex trace-class inputs and N=0. -/
theorem qsi_implemented_weyl (mu N : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hN : 0 ≤ N) (hCP : (qsiInfinitesimalCP D).PosSemidef) :
    ActualGaussianWeylLaw (qsiImplementedChannel mu N D hD hN hCP)
      (qsiXMatrix mu N) (qsiNoise mu N D) := by
  unfold qsiImplementedChannel
  split_ifs with hz
  · subst N
    have hx : qsiXMatrix mu 0 = 1 := by simp [qsiXMatrix]
    rw [hx,qsiNoise_zero]
    exact actual_gaussian_identity
  · exact qsi_positive_implemented_weyl mu N D hD (lt_of_le_of_ne hN (Ne.symm hz)) hCP

/-- Same original law forces equality of complete reference-compatible channels. -/
theorem qsi_implemented_unique (mu N : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hN : 0 ≤ N) (hCP : (qsiInfinitesimalCP D).PosSemidef)
    (C : FockChannel ℕ ℕ) (hC : ActualGaussianWeylLaw C (qsiXMatrix mu N) (qsiNoise mu N D)) :
    C = qsiImplementedChannel mu N D hD hN hCP :=
  actual_gaussian_weyl_unique C _ _ _ hC (qsi_implemented_weyl mu N D hD hN hCP)

/-- The original anisotropic semigroup law is an equality of actual channels. -/
theorem qsi_implemented_semigroup (mu N h : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hN : 0 ≤ N) (hh : 0 ≤ h) (hCP : (qsiInfinitesimalCP D).PosSemidef) :
    qsiImplementedChannel mu (N+h) D hD (add_nonneg hN hh) hCP =
      (qsiImplementedChannel mu h D hD hh hCP).comp
        (qsiImplementedChannel mu N D hD hN hCP) := by
  apply actual_gaussian_weyl_unique _ _ (qsiXMatrix mu (N+h)) (qsiNoise mu (N+h) D)
    (qsi_implemented_weyl mu (N+h) D hD (add_nonneg hN hh) hCP)
  have hcomp := actual_gaussian_weyl_comp _ _ _ _ _ _
    (qsi_implemented_weyl mu N D hD hN hCP) (qsi_implemented_weyl mu h D hD hh hCP)
  simpa only [qsiXMatrix_semigroup,qsiNoise_semigroup,Mat2.transpose] using hcomp

/-- Every joint trace-class input and every external reference are retained. -/
theorem qsi_implemented_reference_semigroup (mu N h : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hN : 0 ≤ N) (hh : 0 ≤ h) (hCP : (qsiInfinitesimalCP D).PosSemidef)
    (kappa : Type) (T : FockTraceClass (ℕ × kappa)) :
    (qsiImplementedChannel mu (N+h) D hD (add_nonneg hN hh) hCP).tensor kappa T =
      (qsiImplementedChannel mu h D hD hh hCP).tensor kappa
        ((qsiImplementedChannel mu N D hD hN hCP).tensor kappa T) :=
  congrArg (fun C : FockChannel ℕ ℕ => C.tensor kappa T)
    (qsi_implemented_semigroup mu N h D hD hN hh hCP)

/-- Entanglement breaking persists by proved actual local postprocessing. -/
theorem qsi_implemented_eb_persistence (mu N h : ℝ) (D : Mat2) (hD : D.IsSymm)
    (hN : 0 ≤ N) (hh : 0 ≤ h) (hCP : (qsiInfinitesimalCP D).PosSemidef)
    (hEB : (qsiImplementedChannel mu N D hD hN hCP).IsEntanglementBreaking) :
    (qsiImplementedChannel mu (N+h) D hD (add_nonneg hN hh) hCP).IsEntanglementBreaking := by
  rw [qsi_implemented_semigroup mu N h D hD hN hh hCP]
  exact FockChannel.eb_postprocessing _ _ hEB

end Mukanov.Bosonic

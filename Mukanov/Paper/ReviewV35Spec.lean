import Mukanov.Bosonic.WeylAffineTransport

/-! Independent source-facing specifications for external review v26.
The statements use the original tensor Weyl operators and coefficient graphs.
The general MS/QSI implementer and retained-environment construction remain
separate from these implications about an already supplied actual unitary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.PaperSpecV35
open Mukanov.Bosonic InnerProductSpace

/-- Strong differentiation on every vector of the original common domain. -/
def OriginalCommonDomainStrongDerivative : Prop :=
  ∀ (a : (Fin 2 × Fin 2) → ℝ) (x : FockSpace (ℕ × ℕ))
    (R : (Fin 2 × Fin 2) → FockSpace (ℕ × ℕ)),
    (∀ i, HasQuadratureImage i x (R i)) →
    HasDerivAt (fun t : ℝ =>
      fockTensorOperator
        (weyl (WithLp.toLp 2 (fun j : Fin 2 => t * a (0, j))))
        (weyl (WithLp.toLp 2 (fun j : Fin 2 => t * a (1, j)))) x)
      (Complex.I • ∑ i, (a i : ℂ) • R i) 0

theorem originalCommonDomainStrongDerivative_checked : OriginalCommonDomainStrongDerivative := by
  intro a x R hR
  exact joint_weyl_common_generator a x R hR

/-- A coordinate strong derivative recovers the literal old coefficient graph. -/
def OriginalCoefficientGraphRecovery : Prop :=
  ∀ (i : Fin 2 × Fin 2) (y z : FockSpace (ℕ × ℕ)),
    HasDerivAt (fun t : ℝ =>
      fockTensorOperator
        (weyl (WithLp.toLp 2 (fun j : Fin 2 => t * (if (0, j) = i then 1 else 0))))
        (weyl (WithLp.toLp 2 (fun j : Fin 2 => t * (if (1, j) = i then 1 else 0)))) y)
      (Complex.I • z) 0 → HasQuadratureImage i y z

theorem originalCoefficientGraphRecovery_checked : OriginalCoefficientGraphRecovery := by
  intro i y z h
  exact quadrature_graph_of_weyl_derivative i h

/-- The hypothesis concerns bounded Weyl observables, and the conclusion
supplies the original unbounded graph action on its common domain. -/
def OriginalUnitaryWeylGraphTransport : Prop :=
  ∀ (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (S : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℝ)
    (b : (Fin 2 × Fin 2) → ℝ),
    (∀ (a : (Fin 2 × Fin 2) → ℝ) (x : FockSpace (ℕ × ℕ)),
      fockTensorOperator
        (weyl (WithLp.toLp 2 (fun j : Fin 2 => a (0, j))))
        (weyl (WithLp.toLp 2 (fun j : Fin 2 => a (1, j)))) (U x) =
      Complex.exp (Complex.I * ((∑ i, a i * b i : ℝ) : ℂ)) •
        U (fockTensorOperator
          (weyl (WithLp.toLp 2 (fun j : Fin 2 => ∑ i, a i * S i (0, j))))
          (weyl (WithLp.toLp 2 (fun j : Fin 2 => ∑ i, a i * S i (1, j)))) x)) →
    ∀ (x : FockSpace (ℕ × ℕ))
      (R : (Fin 2 × Fin 2) → FockSpace (ℕ × ℕ)),
      (∀ i, HasQuadratureImage i x (R i)) → ∀ i,
      HasQuadratureImage i (U x) (U ((∑ j, (S i j : ℂ) • R j) + (b i : ℂ) • x))

theorem originalUnitaryWeylGraphTransport_checked : OriginalUnitaryWeylGraphTransport := by
  intro U S b hW x R hR i
  exact unitary_graph_action_of_weyl_intertwining U S b hW x R hR i

/-- Same actual mixed output, with finite energy and covariance as conclusions.
No output domain, output covariance, Gaussianity, or graph-transport premise. -/
def OriginalUnitaryWeylMixedMoments : Prop :=
  ∀ (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator)
    (U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ))
    (S : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℝ)
    (b : (Fin 2 × Fin 2) → ℝ),
    (∀ (a : (Fin 2 × Fin 2) → ℝ) (x : FockSpace (ℕ × ℕ)),
      fockTensorOperator
        (weyl (WithLp.toLp 2 (fun j : Fin 2 => a (0, j))))
        (weyl (WithLp.toLp 2 (fun j : Fin 2 => a (1, j)))) (U x) =
      Complex.exp (Complex.I * ((∑ i, a i * b i : ℝ) : ℂ)) •
        U (fockTensorOperator
          (weyl (WithLp.toLp 2 (fun j : Fin 2 => ∑ i, a i * S i (0, j))))
          (weyl (WithLp.toLp 2 (fun j : Fin 2 => ∑ i, a i * S i (1, j)))) x)) →
    HasFiniteFockEnergy (fockUnitaryDensity U rho).operator ∧
      HasFockCovariance (fockUnitaryDensity U rho).operator
        (fun i => (∑ j, S i j * densityQuadratureMean rho he j) + b i)
        (fun i j => ∑ a, ∑ c, S i a * finiteEnergyCovariance rho he a c * S j c)

theorem originalUnitaryWeylMixedMoments_checked : OriginalUnitaryWeylMixedMoments := by
  intro rho he U S b hW
  exact unitary_weyl_finite_energy_covariance rho he U S b hW

end Mukanov.PaperSpecV35

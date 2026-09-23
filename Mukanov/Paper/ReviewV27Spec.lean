import Mukanov.Bosonic.CenteredNoisyCovariance
import Mukanov.Bosonic.CovariancePositivity
import Mukanov.Bosonic.PureLossLocal

/-! Independent v27 source contracts. Weighted energy and whole-range
quadrature coefficients are written literally. Actual covariance existence is
not promoted to an explicit Gaussian X,Y formula or full-paper completion. -/
set_option maxHeartbeats 800000
noncomputable section
namespace Mukanov.PaperSpecV27
open Mukanov.Bosonic Mukanov.Bosonic.FockTraceClass
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

def LiteralFiniteEnergy (rho : FockOperator (ℕ × ℕ)) : Prop :=
  Summable (fun p : ℕ × ℕ=>((p.1:ℝ)+p.2+1)*(inner ℂ (ket p) (rho (ket p))).re)

lemma literal_finite_energy_iff (rho : FockOperator (ℕ × ℕ)) :
    LiteralFiniteEnergy rho ↔ HasFiniteFockEnergy rho := Iff.rfl

def OriginalHilbertSchmidtRows : Prop :=
  ∀ (ι κ : Type) (r : ι → FockSpace κ),Summable (fun i=>‖r i‖^2) →
    ∃ A : FockSpace κ →L[ℂ] FockSpace ι,
      (∀ x i,A x i=inner ℂ (r i) x) ∧
      IsFockHilbertSchmidt A ∧ fockHSNorm A^2=∑' i,‖r i‖^2

theorem originalHilbertSchmidtRows_checked : OriginalHilbertSchmidtRows := by
  intro ι κ r hr
  exact ⟨fockRowOperator r hr,fock_row_operator_apply r hr,fock_row_operator_hs r hr⟩

/-- The images are proved for EVERY x in the range of the actual square
root. Positivity and weighted energy are hypotheses, not Gaussianity/purity. -/
def OriginalFiniteEnergyQuadratures : Prop :=
  ∀ rho : FockOperator (ℕ × ℕ),0≤rho → LiteralFiniteEnergy rho →
    ∃ F : (Fin 2 × Fin 2) → FockOperator (ℕ × ℕ),
      (∀ i,IsFockHilbertSchmidt (F i)) ∧
      (∀ i x p,F i x p=quadratureCoefficient i (CFC.sqrt rho x) p)

theorem originalFiniteEnergyQuadratures_checked : OriginalFiniteEnergyQuadratures := by
  intro rho hp he
  exact finite_energy_quadrature_images rho hp he

/-- The unmodified mixed covariance predicate has actual centered HS
images, real means and trace-one density; it is not an abstract supplied V. -/
def OriginalIntrinsicCovariance : Prop :=
  ∀ rho : FockDensity (ℕ × ℕ),LiteralFiniteEnergy rho.operator →
    ∃ (d : (Fin 2 × Fin 2) → ℝ) (V : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℝ),
      HasFockCovariance rho.operator d V ∧ (∀ i j,V i j=V j i) ∧ (∀ i,0≤V i i)

theorem originalIntrinsicCovariance_checked : OriginalIntrinsicCovariance := by
  intro rho he
  exact ⟨densityQuadratureMean rho he,finiteEnergyCovariance rho he,
    finite_energy_density_covariance rho he,finite_energy_covariance_symmetric rho he,
    finite_energy_covariance_diagonal_nonneg rho he⟩

def OriginalLossEnergyPreservation : Prop :=
  ∀ (eta : ℝ) (he0 : 0≤eta) (he1 : eta≤1) (rho : FockTraceClass (ℕ × ℕ)),
    0≤rho.val → LiteralFiniteEnergy rho.val →
      LiteralFiniteEnergy (pureLoss eta he0 he1 rho).val ∧
      (∑' p : ℕ × ℕ,((p.1:ℝ)+p.2+1)*
        (inner ℂ (ket p) ((pureLoss eta he0 he1 rho).val (ket p))).re)≤
      ∑' p : ℕ × ℕ,((p.1:ℝ)+p.2+1)*(inner ℂ (ket p) (rho.val (ket p))).re

theorem originalLossEnergyPreservation_checked : OriginalLossEnergyPreservation := by
  intro eta he0 he1 rho hp he
  exact pure_loss_energy_bound eta he0 he1 rho hp he

/-- The same actual noisy source output has both intrinsic centered mixed
covariance and a trace-class NPT witness. Its old pure predicate is false. -/
def OriginalNoisyCenteredCovariance : Prop :=
  ∀ (n eta : ℝ) (hn : 0<n) (he0 : 0<eta) (he1 : eta<1),
    let rho := (pureLossDensity eta he0.le he1.le (sourceTMSV n hn)).operator
    ∃ V,HasFockCovariance rho 0 V ∧ ¬HasPureFockCovariance rho V ∧
      ∃ T : FockTraceClass (ℕ × ℕ),HasReferencePartialTranspose rho T.val ∧
        IsSelfAdjoint T.val ∧ fockTrace T.val=1 ∧ ¬0≤T.val ∧ 0<Real.log (fockTraceNorm T.val)

theorem originalNoisyCenteredCovariance_checked : OriginalNoisyCenteredCovariance := by
  intro n eta hn he0 he1
  obtain ⟨V,hV,hpure⟩ := source_tmsv_loss_mixed_centered_covariance n eta hn he0 he1
  exact ⟨V,hV,hpure,source_tmsv_loss_npt n eta hn he0 he1.le⟩

def OriginalPositivePTMoments : Prop :=
  ∀ (rho : FockDensity (ℕ × ℕ)) (T : FockTraceClass (ℕ × ℕ)),
    LiteralFiniteEnergy rho.operator →
    (∀ i j k l,inner ℂ (ket (i,k)) (T.val (ket (j,l)))=
      inner ℂ (ket (i,l)) (rho.operator (ket (j,k)))) → 0≤T.val →
    LiteralFiniteEnergy T.val ∧
    (∀ side n,HasFockNumberMoment T.val side n ↔ HasFockNumberMoment rho.operator side n) ∧
    ∃ d V,HasFockCovariance T.val d V

theorem originalPositivePTMoments_checked : OriginalPositivePTMoments := by
  intro rho T he hPT hp
  exact ⟨(reference_pt_finite_energy hPT).mpr he,reference_pt_number_moment hPT,
    positive_pt_intrinsic_covariance rho he T hPT hp⟩

def OriginalHilbertSchmidtRowGram : Prop :=
  ∀ (ι κ : Type) (A B : FockSpace ι →L[ℂ] FockSpace κ),
    IsFockHilbertSchmidt A → IsFockHilbertSchmidt B →
    Summable (fun p : ι × κ=>inner ℂ (A (ket p.1) p.2) (B (ket p.1) p.2)) ∧
    fockHSInner A B=fockHSInner B.adjoint A.adjoint

theorem originalHilbertSchmidtRowGram_checked : OriginalHilbertSchmidtRowGram := by
  intro ι κ A B hA hB
  exact ⟨hs_entry_inner_summable A B hA hB,fock_hs_inner_adjoint_flip A B hA hB⟩

/-- The mean is not an arbitrary input parameter, and matrix positivity is
stronger than nonnegative diagonal entries. No Gaussianity is assumed. -/
def OriginalMixedMomentsUniquePositive : Prop :=
  ∀ (rho : FockOperator (ℕ × ℕ)) (d e : (Fin 2 × Fin 2) → ℝ)
    (V W : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ),
    HasFockCovariance rho d V → HasFockCovariance rho e W →
      d=e ∧ V=W ∧ Matrix.PosSemidef V ∧
      ∀ x : (Fin 2 × Fin 2) → ℝ,0≤∑ i,∑ j,x i*V i j*x j

theorem originalMixedMomentsUniquePositive_checked : OriginalMixedMomentsUniquePositive := by
  intro rho d e V W hV hW
  obtain ⟨hd,hM⟩ := mixed_fock_moments_unique hV hW
  exact ⟨hd,hM,mixed_fock_covariance_posSemidef hV,mixed_fock_variance_nonneg hV⟩

end Mukanov.PaperSpecV27

import Mukanov.Bosonic.WeylGraphRecovery
import Mukanov.Bosonic.HilbertSchmidtGram
import Mukanov.Bosonic.AffineCovarianceTransport
import Mukanov.Bosonic.JointCharacteristic
import Mathlib.Analysis.Normed.Group.Tannery

/-! Bounded Weyl difference quotients of the actual positive square root.
Every trace identity precedes any unbounded output-moment assertion. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open InnerProductSpace FockTraceClass Filter Topology MeasureTheory
open scoped ENNReal ComplexOrder

def densityWeylCharacteristic (rho : FockDensity (ℕ × ℕ)) (a : JointQuadratureDirection) : ℂ :=
  boundedPairing (jointWeyl a) (ofDensity rho)

lemma density_sqrt_bounded_trace (rho : FockDensity (ℕ × ℕ)) (B : FockOperator (ℕ × ℕ)) :
    fockHSInner (CFC.sqrt rho.operator) (B.comp (CFC.sqrt rho.operator)) =
      boundedPairing B (ofDensity rho) := by
  have hQ := density_sqrt_hs rho
  have hB := (hs_left_ideal B (CFC.sqrt rho.operator) hQ).1
  have hq : (CFC.sqrt rho.operator).adjoint=CFC.sqrt rho.operator :=
    (CFC.sqrt_nonneg rho.operator).isSelfAdjoint
  rw [fock_hs_inner_adjoint_flip _ _ hQ hB,hs_inner_eq_trace,
    ContinuousLinearMap.adjoint_adjoint,hq,bounded_pairing_apply]
  change fockTrace (B*CFC.sqrt rho.operator*CFC.sqrt rho.operator) = fockTrace (B*rho.operator)
  rw [mul_assoc,CFC.sqrt_mul_sqrt_self rho.operator rho.positive]

lemma fock_hs_square_inner {ι κ : Type*} (A : FockSpace ι →L[ℂ] FockSpace κ)
    (hA : IsFockHilbertSchmidt A) : fockHSSquare A=(fockHSInner A A).re := by
  change fockHSSquare A=RCLike.re (inner ℂ (hsColumns A hA) (hsColumns A hA))
  rw [inner_self_eq_norm_sq,hs_columns_norm,hs_norm_sq]

lemma joint_weyl_hs_gram (a : JointQuadratureDirection) (Q : FockOperator (ℕ × ℕ)) :
    fockHSInner ((jointWeyl a).comp Q) ((jointWeyl a).comp Q)=fockHSInner Q Q := by
  apply tsum_congr
  intro k
  simp only [ContinuousLinearMap.comp_apply,jointWeyl,joint_displacement_inner]

lemma joint_weyl_hs_square (a : JointQuadratureDirection) (Q : FockOperator (ℕ × ℕ)) :
    fockHSSquare ((jointWeyl a).comp Q)=fockHSSquare Q := by
  simp only [fockHSSquare,ContinuousLinearMap.comp_apply,jointWeyl,joint_displacement_norm]

lemma fock_hs_square_smul {ι κ : Type*} (z : ℂ) (A : FockSpace ι →L[ℂ] FockSpace κ) :
    fockHSSquare (z • A)=‖z‖^2*fockHSSquare A := by
  simp only [fockHSSquare,ContinuousLinearMap.smul_apply,norm_smul,mul_pow,tsum_mul_left]

/-- A square-root density vector in the existing Hilbert--Schmidt column space. -/
def densityWeylHS (rho : FockDensity (ℕ × ℕ)) (a : JointQuadratureDirection) :
    lp (fun _ : ℕ × ℕ => FockSpace (ℕ × ℕ)) 2 :=
  hsColumns ((jointWeyl a).comp (CFC.sqrt rho.operator))
    (hs_left_ideal _ _ (density_sqrt_hs rho)).1

lemma density_weyl_hs_zero (rho : FockDensity (ℕ × ℕ)) :
    densityWeylHS rho 0 = hsColumns (CFC.sqrt rho.operator) (density_sqrt_hs rho) := by
  apply lp.ext
  funext k
  simp [densityWeylHS,hsColumns]

lemma density_weyl_hs_norm_sq (rho : FockDensity (ℕ × ℕ)) (a : JointQuadratureDirection) :
    ‖densityWeylHS rho a‖^2=1 := by
  have hi : inner ℂ (densityWeylHS rho a) (densityWeylHS rho a)=1 := by
    change fockHSInner _ _=1
    rw [joint_weyl_hs_gram,density_sqrt_hs_inner]
  calc
    _ = RCLike.re (inner ℂ (densityWeylHS rho a) (densityWeylHS rho a)) := norm_sq_eq_re_inner _
    _ = 1 := by rw [hi]; rfl

lemma density_weyl_hs_root_pairing (rho : FockDensity (ℕ × ℕ)) (a : JointQuadratureDirection) :
    inner ℂ (densityWeylHS rho 0) (densityWeylHS rho a)=densityWeylCharacteristic rho a := by
  rw [density_weyl_hs_zero]
  exact density_sqrt_bounded_trace rho (jointWeyl a)

lemma density_weyl_hs_difference (rho : FockDensity (ℕ × ℕ)) (a : JointQuadratureDirection) :
    ‖densityWeylHS rho a-densityWeylHS rho 0‖^2 = 2*(1-(densityWeylCharacteristic rho a).re) := by
  rw [norm_sub_sq (𝕜:=ℂ),density_weyl_hs_norm_sq,density_weyl_hs_norm_sq,
    inner_re_symm,density_weyl_hs_root_pairing]
  change 1 - 2*(densityWeylCharacteristic rho a).re + 1 = _
  ring

/-- A bounded operator for each nonzero t, with no unbounded generator premise. -/
def densityWeylSlope (rho : FockDensity (ℕ × ℕ)) (a : JointQuadratureDirection) (t : ℝ) :
    FockOperator (ℕ × ℕ) :=
  (t : ℂ)⁻¹ • ((jointWeyl (t • a)).comp (CFC.sqrt rho.operator)-CFC.sqrt rho.operator)

lemma density_weyl_slope_hs (rho : FockDensity (ℕ × ℕ)) (a : JointQuadratureDirection) (t : ℝ) :
    IsFockHilbertSchmidt (densityWeylSlope rho a t) :=
  hs_smul _ _ (hs_sub _ _ (hs_left_ideal _ _ (density_sqrt_hs rho)).1 (density_sqrt_hs rho))

lemma density_weyl_slope_columns (rho : FockDensity (ℕ × ℕ)) (a : JointQuadratureDirection) (t : ℝ) :
    hsColumns (densityWeylSlope rho a t) (density_weyl_slope_hs rho a t)=
      (t : ℂ)⁻¹ • (densityWeylHS rho (t • a)-densityWeylHS rho 0) := by
  apply lp.ext
  funext k
  simp [hsColumns,densityWeylHS,densityWeylSlope]

/-- The bounded characteristic gives exactly the square of the HS difference quotient. -/
theorem density_weyl_slope_square (rho : FockDensity (ℕ × ℕ)) (a : JointQuadratureDirection) (t : ℝ) :
    fockHSSquare (densityWeylSlope rho a t) =
      2*(1-(densityWeylCharacteristic rho (t • a)).re)/t^2 := by
  rw [← hs_norm_sq,← hs_columns_norm _ (density_weyl_slope_hs rho a t),density_weyl_slope_columns,
    norm_smul,mul_pow,density_weyl_hs_difference]
  simp only [norm_inv,Complex.norm_real,Real.norm_eq_abs,inv_pow,sq_abs]
  ring

lemma density_weyl_characteristic_zero (rho : FockDensity (ℕ × ℕ)) :
    densityWeylCharacteristic rho 0=1 := by
  rw [densityWeylCharacteristic,joint_weyl_zero,bounded_pairing_apply]
  change fockTrace rho.operator=1
  exact rho.trace_one


end Mukanov.Bosonic

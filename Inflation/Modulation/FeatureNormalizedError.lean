import Inflation.Modulation.FeatureRowBounds

/-! The normalized feature expansion with a proved positive denominator.
The exact polynomial dependence on kick strength is preserved. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Features
open scoped Matrix.Norms.L2Operator

theorem normalized_feature_row_error (w : Row4) (hw : w ≠ 0) (E : Mat4) (g e : ℝ)
    (he : 0≤e) (hesmall : e≤1/64) (hE : ∀ i j,|E i j|≤e) :
    rowMass w/4≤covarianceRowForm w ((1/2 : ℝ) • (1 : Mat4)+E) ∧
    |featureRowNumerator w ((1/2 : ℝ) • (1 : Mat4)+E) g /
      covarianceRowForm w ((1/2 : ℝ) • (1 : Mat4)+E)-vacuumFeatureLeading w g|≤228*e*(|g|+g^2) := by
  let D := rowMass w
  have hD : 0<D := rowMass_pos w hw
  have hform := covarianceRowForm_bound w E e he hE
  have hnum := featureRowPerturbation_bound w E g e he hE
  have hnum0 := vacuumFeatureNumerator_bound w g
  have hsmall : 16*D*e≤D/4 := by nlinarith
  have hden : D/4≤covarianceRowForm w ((1/2 : ℝ) • (1 : Mat4)+E) := by
    rw [covarianceRowForm_vacuum]
    have hh := (abs_le.mp hform).1
    dsimp [D] at *
    linarith
  refine ⟨hden,?_⟩
  let a := vacuumFeatureNumerator w g/D
  let n := featureRowPerturbation w E g/D
  let v := covarianceRowForm w E/D
  have ha : |a|≤|g|+g^2/2 := by
    dsimp only [a]
    rw [abs_div,abs_of_pos hD]
    apply (div_le_iff₀ hD).mpr
    nlinarith only [hnum0]
  have hn : |n|≤e*(8*|g|+g^2) := by
    dsimp only [n]
    rw [abs_div,abs_of_pos hD]
    apply (div_le_iff₀ hD).mpr
    nlinarith only [hnum]
  have hv : |v|≤16*e := by
    dsimp only [v]
    rw [abs_div,abs_of_pos hD]
    apply (div_le_iff₀ hD).mpr
    nlinarith only [hform]
  have hvrange : 16*e≤1/4 := by linarith
  have hbpos : 0<1/2+v := by have hh := (abs_le.mp hv).1;linarith
  have hdenpos : 0<covarianceRowForm w ((1/2 : ℝ) • (1 : Mat4)+E) := lt_of_lt_of_le (by positivity) hden
  have hdenform : D/2+covarianceRowForm w E ≠ 0 := by
    simpa only [covarianceRowForm_vacuum] using hdenpos.ne'
  have heq : featureRowNumerator w ((1/2 : ℝ) • (1 : Mat4)+E) g /
      covarianceRowForm w ((1/2 : ℝ) • (1 : Mat4)+E)-vacuumFeatureLeading w g=
      (a+n)/(1/2+v)-2*a := by
    rw [featureRowNumerator_vacuum,covarianceRowForm_vacuum]
    change (vacuumFeatureNumerator w g+featureRowPerturbation w E g)/(D/2+covarianceRowForm w E)-
      (-2*g*w q*w p+g^2*(w p)^2)/D=_
    have hb : 1/2+covarianceRowForm w E/D ≠ 0 := hbpos.ne'
    dsimp [a,n,v]
    field_simp [hD.ne',hdenform,hb]
    dsimp [vacuumFeatureNumerator]
    ring
  rw [heq]
  apply (normalized_ratio_error a n v (|g|+g^2/2) (e*(8*|g|+g^2)) (16*e) ha hn hv hvrange).trans
  nlinarith [mul_nonneg he (abs_nonneg g),mul_nonneg he (sq_nonneg g)]

def featureEnvelopeFraction (w : Row4) : ℝ := rowSq (systemRow w)/rowMass w

def featureFastPhase (w : Row4) : ℝ := Complex.arg ⟨w q,w p⟩

theorem feature_polar_identity (w : Row4) (g : ℝ) :
    vacuumFeatureLeading w g=featureEnvelopeFraction w*
      (-g*Real.sin (2*featureFastPhase w)+g^2*(Real.sin (featureFastPhase w))^2) := by
  let z : ℂ := ⟨w q,w p⟩
  have hc : ‖z‖*Real.cos z.arg=w q := Complex.norm_mul_cos_arg z
  have hs : ‖z‖*Real.sin z.arg=w p := Complex.norm_mul_sin_arg z
  have hsq : ‖z‖^2=(w q)^2+(w p)^2 := by
    rw [Complex.sq_norm]
    dsimp [Complex.normSq,z]
    ring
  have hrow : rowSq (systemRow w)=(w q)^2+(w p)^2 := by
    simp [rowSq,rowDot,systemRow,q,p,pow_two]
  unfold vacuumFeatureLeading featureEnvelopeFraction featureFastPhase
  change (-2*g*w q*w p+g^2*(w p)^2)/rowMass w=
    rowSq (systemRow w)/rowMass w*(-g*Real.sin (2*z.arg)+g^2*(Real.sin z.arg)^2)
  rw [hrow,← hsq,← hc,← hs,Real.sin_two_mul]
  ring

theorem covarianceRowForm_physical (S V : Mat4) :
    covarianceRowForm (observeRow S) V=(S*V*S.transpose) q q := by
  simp [covarianceRowForm,observeRow,Matrix.mul_apply,Matrix.transpose_apply,
    Fintype.sum_prod_type,Fin.sum_univ_two]
  ring

theorem featureRowNumerator_physical (S V : Mat4) (g : ℝ) (hV : V.transpose=V) :
    featureRowNumerator (observeRow S) V g=covarianceChange S V g q q := by
  rw [equation62 S V hV g]
  simp [featureRowNumerator,responseA,responseB,featureVariance,observeRow,Matrix.mul_apply]

end Inflation.Modulation

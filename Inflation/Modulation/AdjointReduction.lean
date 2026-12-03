import Inflation.MukhanovSasaki.Generator

/-! Scalar differential operators derived from the physical generator with
M²=m²+r². The pointwise identities use jets consisting of derivative values
of differentiable solutions. -/
noncomputable section
set_option autoImplicit false
namespace Inflation.Modulation

def physicalMassSq (r m : ℝ) : ℝ := m^2+r^2

theorem physicalMassSq_pos (r m : ℝ) (hr : r ≠ 0) : 0<physicalMassSq r m := by
  unfold physicalMassSq
  positivity

/-- The four-coordinate row uses the manuscript phase ordering. -/
def packRow (a b c d : ℝ) : Phase → ℝ := fun i => (!![a,b;c,d]) i.1 i.2

def adjointAction (x r m : ℝ) (w : Phase → ℝ) : Phase → ℝ :=
  fun j => -∑ i : Phase,w i*msGenerator x r (physicalMassSq r m) i j

theorem original_adjoint_coordinates (x r m a b c d : ℝ) :
    adjointAction x r m (packRow a b c d)=
      packRow (a/x-b) (a-b/x+r*d/x)
        (-r*a/x+c/x-(1+physicalMassSq r m/x^2)*d) (c-d/x) := by
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [adjointAction,packRow,msGenerator,fromBlocks,Mat2.ofEntries,
      Fintype.sum_prod_type,Fin.sum_univ_two] <;> ring

/-- The adjoint system reconstructed at a point from two second-order equations. -/
theorem adjoint_pair_reconstruction (x r m a a1 a2 d d1 d2 : ℝ) (hx : x ≠ 0)
    (ha : a2+a+r/x*d=0)
    (hd : d2+(1+(physicalMassSq r m-2)/x^2)*d+r/x*a=0) :
    adjointAction x r m (packRow a (a/x-a1) (d1+d/x) d)=
      packRow a1 (a1/x-a/x^2-a2) (d2+d1/x-d/x^2) d1 := by
  rw [original_adjoint_coordinates]
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp [packRow]
  all_goals field_simp [hx] at * ; nlinarith [congrArg (fun y : ℝ => x*y) ha]

/-- The fourth-order curvature operator obtained by eliminating the entropy component. -/
def curvatureFourth (x r m a a1 a2 a3 a4 : ℝ) : ℝ :=
  x^2*a4+2*x*a3+(2*x^2+physicalMassSq r m-2)*a2+2*x*a1+(x^2+m^2-2)*a

/-- Eliminating d=-x(a''+a)/r from the adjoint system gives the fourth-order curvature equation. -/
theorem curvature_fourth_elimination (x r m a a1 a2 a3 a4 : ℝ)
    (hx : x ≠ 0) (hr : r ≠ 0) :
    (-(2*(a3+a1)+x*(a4+a2))/r)+
      (1+(physicalMassSq r m-2)/x^2)*(-x*(a2+a)/r)+r/x*a=
        -curvatureFourth x r m a a1 a2 a3 a4/(r*x) := by
  unfold curvatureFourth physicalMassSq
  field_simp
  ring

def indicial (r m n : ℝ) : ℝ := n*(n-1)*(n*(n-3)+physicalMassSq r m)

/-- The indicial polynomial follows from inserting x^n in the most singular terms. -/
theorem indicial_factorization (r m n : ℝ) :
    n*(n-1)*(n-2)*(n-3)+2*n*(n-1)*(n-2)+
      (physicalMassSq r m-2)*n*(n-1)=indicial r m n := by
  unfold indicial
  ring

theorem indicial_positive (r m : ℝ) (hr : r ≠ 0) {n : ℝ} (hn : 3≤n) :
    0 < indicial r m n := by
  have hM := physicalMassSq_pos r m hr
  have hpoly : 0<n*(n-3)+physicalMassSq r m := by nlinarith
  exact mul_pos (mul_pos (by linarith) (by linarith)) hpoly

/-- The cubic coefficient of the normalized regular solution with a'(0)=1. -/
theorem normalized_cubic_coefficient (r m A : ℝ) (hr : r ≠ 0)
    (h : 6*physicalMassSq r m*A+m^2=0) :
    A= -m^2/(6*physicalMassSq r m) := by
  have hM := physicalMassSq_pos r m hr
  apply (eq_div_iff (by positivity : 6*physicalMassSq r m ≠ 0)).mpr
  linarith

/-- The leading coefficients of the regular adjoint solution. -/
theorem regular_series_coefficients (r m : ℝ) (hr : r ≠ 0) :
    let A := -m^2/(6*physicalMassSq r m);
    -2*A=m^2/(3*physicalMassSq r m) ∧
    -(6*A+1)/r= -r/physicalMassSq r m ∧
    -3*(6*A+1)/r= -3*r/physicalMassSq r m := by
  have hM := (physicalMassSq_pos r m hr).ne'
  dsimp
  constructor
  · ring
  constructor <;> unfold physicalMassSq at * <;> field_simp <;> ring

/-- The transformed Fourier equation as a differential-operator identity. -/
def fourierFourth (x r m B B1 B2 B3 B4 : ℝ) : ℝ :=
  x^2*B4+6*x*B3+(2*x^2+physicalMassSq r m+4)*B2+6*x*B1+(x^2+m^2)*B

def legendreTransformValue (x r m B B1 B2 : ℝ) : ℝ :=
  x^2*B2+2*x*B1+(x^2+physicalMassSq r m-2)*B

theorem transformed_operator_identity (x r m B B1 B2 B3 B4 : ℝ) :
    x^2*B4+6*x*B3+(x^2+physicalMassSq r m+4)*B2+4*x*B1+2*B+
      legendreTransformValue x r m B B1 B2-r^2*B=
        fourierFourth x r m B B1 B2 B3 B4 := by
  unfold legendreTransformValue fourierFourth physicalMassSq
  ring

/-- The Fourier representation reconstructs both adjoint equations. -/
theorem fourier_adjoint_reconstruction (x r m B B1 B2 B3 B4 : ℝ)
    (hx : x ≠ 0) (hr : r ≠ 0) (hB : fourierFourth x r m B B1 B2 B3 B4=0) :
    let a := legendreTransformValue x r m B B1 B2/r^2
    let a2 := (x^2*B4+6*x*B3+(x^2+physicalMassSq r m+4)*B2+4*x*B1+2*B)/r^2
    let d := -x*B/r
    let d2 := -(2*B1+x*B2)/r
    a2+a+r/x*d=0 ∧ d2+(1+(physicalMassSq r m-2)/x^2)*d+r/x*a=0 := by
  dsimp
  have he := transformed_operator_identity x r m B B1 B2 B3 B4
  constructor
  · field_simp [hx,hr]
    nlinarith [he,hB]
  · unfold legendreTransformValue
    field_simp [hx,hr]
    ring

end Inflation.Modulation

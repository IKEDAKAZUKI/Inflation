import Inflation.Modulation.ActualFourierEquation
import Inflation.Modulation.PhysicalRegularity

/-! The physical adjoint solution is reconstructed from the actual convergent
Fourier integral. Its differential equation and conserved pairing use the
original MS generator at every positive scale. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open MeasureTheory Set Filter Topology Features

def physicalFourierJet (r m : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (fourierMoment (normalizedLegendreCurve r (physicalMassSq r m)).value n x).im

theorem physicalFourierJet_hasDerivAt (r m : ℝ) (hr : r ≠ 0) (n : ℕ) (x : ℝ) :
    HasDerivAt (physicalFourierJet r m n) (physicalFourierJet r m (n+1) x) x := by
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x
    (actual_legendre_fourier_hasDerivAt r (physicalMassSq r m) hr n x)
  simpa only [Function.comp_def,Complex.imCLM_apply,physicalFourierJet] using! h

theorem physicalFourierJet_equation (r m : ℝ) (hr : r ≠ 0) (x : ℝ) :
    fourierFourth x r m (physicalFourierJet r m 0 x) (physicalFourierJet r m 1 x)
      (physicalFourierJet r m 2 x) (physicalFourierJet r m 3 x) (physicalFourierJet r m 4 x)=0 := by
  have h := congrArg Complex.im (actual_legendre_fourier_equation r m hr x)
  norm_num [pow_two,Complex.add_im,Complex.mul_im,Complex.add_re,Complex.mul_re] at h
  simpa only [fourierFourth,physicalFourierJet,pow_two] using h

def adjointCurvature (r m : ℝ) (x : ℝ) : ℝ :=
  legendreTransformValue x r m (physicalFourierJet r m 0 x)
    (physicalFourierJet r m 1 x) (physicalFourierJet r m 2 x)/r^2

def adjointCurvatureFirst (r m : ℝ) (x : ℝ) : ℝ :=
  (x^2*physicalFourierJet r m 3 x+4*x*physicalFourierJet r m 2 x+
    (x^2+physicalMassSq r m)*physicalFourierJet r m 1 x+2*x*physicalFourierJet r m 0 x)/r^2

def adjointCurvatureSecond (r m : ℝ) (x : ℝ) : ℝ :=
  (x^2*physicalFourierJet r m 4 x+6*x*physicalFourierJet r m 3 x+
    (x^2+physicalMassSq r m+4)*physicalFourierJet r m 2 x+
    4*x*physicalFourierJet r m 1 x+2*physicalFourierJet r m 0 x)/r^2

def adjointEntropy (r m : ℝ) (x : ℝ) : ℝ := -x*physicalFourierJet r m 0 x/r

def adjointEntropyFirst (r m : ℝ) (x : ℝ) : ℝ :=
  -(physicalFourierJet r m 0 x+x*physicalFourierJet r m 1 x)/r

def adjointEntropySecond (r m : ℝ) (x : ℝ) : ℝ :=
  -(2*physicalFourierJet r m 1 x+x*physicalFourierJet r m 2 x)/r

def actualAdjoint (r m : ℝ) (x : ℝ) : Row4 :=
  packRow (adjointCurvature r m x) (adjointCurvature r m x/x-adjointCurvatureFirst r m x)
    (adjointEntropyFirst r m x+adjointEntropy r m x/x) (adjointEntropy r m x)

theorem adjointCurvature_hasDerivAt (r m : ℝ) (hr : r ≠ 0) (x : ℝ) :
    HasDerivAt (adjointCurvature r m) (adjointCurvatureFirst r m x) x := by
  let B := physicalFourierJet r m
  have h0 := physicalFourierJet_hasDerivAt r m hr 0 x
  have h1 := physicalFourierJet_hasDerivAt r m hr 1 x
  have h2 := physicalFourierJet_hasDerivAt r m hr 2 x
  have hx := hasDerivAt_id x
  have h := ((((hx.pow 2).mul h2).add ((hx.const_mul 2).mul h1)).add
    (((hx.pow 2).add_const (physicalMassSq r m-2)).mul h0)).div_const (r^2)
  convert! h using 1
  · funext t
    dsimp [adjointCurvature,legendreTransformValue]
    ring
  · dsimp [adjointCurvatureFirst]
    norm_num
    ring

theorem adjointCurvatureFirst_hasDerivAt (r m : ℝ) (hr : r ≠ 0) (x : ℝ) :
    HasDerivAt (adjointCurvatureFirst r m) (adjointCurvatureSecond r m x) x := by
  have h0 := physicalFourierJet_hasDerivAt r m hr 0 x
  have h1 := physicalFourierJet_hasDerivAt r m hr 1 x
  have h2 := physicalFourierJet_hasDerivAt r m hr 2 x
  have h3 := physicalFourierJet_hasDerivAt r m hr 3 x
  have hx := hasDerivAt_id x
  have h := (((((hx.pow 2).mul h3).add ((hx.const_mul 4).mul h2)).add
    (((hx.pow 2).add_const (physicalMassSq r m)).mul h1)).add ((hx.const_mul 2).mul h0)).div_const (r^2)
  convert! h using 1
  dsimp [adjointCurvatureSecond]
  norm_num
  ring

theorem adjointEntropy_hasDerivAt (r m : ℝ) (hr : r ≠ 0) (x : ℝ) :
    HasDerivAt (adjointEntropy r m) (adjointEntropyFirst r m x) x := by
  have h := (((hasDerivAt_id x).mul (physicalFourierJet_hasDerivAt r m hr 0 x)).neg).div_const r
  convert! h using 1
  · funext t
    dsimp [adjointEntropy]
    ring
  · dsimp [adjointEntropyFirst]
    ring

theorem adjointEntropyFirst_hasDerivAt (r m : ℝ) (hr : r ≠ 0) (x : ℝ) :
    HasDerivAt (adjointEntropyFirst r m) (adjointEntropySecond r m x) x := by
  have h := (((physicalFourierJet_hasDerivAt r m hr 0 x).add
    ((hasDerivAt_id x).mul (physicalFourierJet_hasDerivAt r m hr 1 x))).neg).div_const r
  convert! h using 1
  dsimp [adjointEntropySecond]
  ring

/-- The Fourier construction satisfies the adjoint differential equations. -/
theorem actualAdjoint_hasDerivAt (r m : ℝ) (hr : r ≠ 0) (x : ℝ) (hx : 0<x) :
    HasDerivAt (actualAdjoint r m) (adjointAction x r m (actualAdjoint r m x)) x := by
  have hODE := fourier_adjoint_reconstruction x r m
    (physicalFourierJet r m 0 x) (physicalFourierJet r m 1 x) (physicalFourierJet r m 2 x)
    (physicalFourierJet r m 3 x) (physicalFourierJet r m 4 x) hx.ne' hr
    (physicalFourierJet_equation r m hr x)
  exact reconstructed_adjoint_hasDerivAt (adjointCurvature r m) (adjointCurvatureFirst r m)
    (adjointEntropy r m) (adjointEntropyFirst r m) x r m
    (adjointCurvatureSecond r m x) (adjointEntropySecond r m x) hx.ne'
    (adjointCurvature_hasDerivAt r m hr x) (adjointCurvatureFirst_hasDerivAt r m hr x)
    (adjointEntropy_hasDerivAt r m hr x) (adjointEntropyFirst_hasDerivAt r m hr x)
    hODE.1 hODE.2

/-- The same adjoint pairs constantly with every column of the physical W. -/
theorem actualAdjoint_physical_pairing (r m : ℝ) (hr : r ≠ 0) (W : ℝ → Mat4)
    (hW : NormalizedPhysicalFlow r m W) (j : Phase) {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    rowPairing (actualAdjoint r m x) (fun i => W x i j)=
      rowPairing (actualAdjoint r m y) (fun i => W y i j) := by
  apply adjoint_pairing_constant (actualAdjoint r m) (fun t i => W t i j) r m
    (actualAdjoint_hasDerivAt r m hr) _ x y hx hy
  intro t ht
  apply hasDerivAt_pi.mpr
  intro i
  exact hasDerivAt_pi.mp (hasDerivAt_pi.mp (normalized_physical_flow_classical r m hW ht) i) j

end Inflation.Modulation

import Inflation.Modulation.LateStableBounds
import Inflation.Modulation.SharpEnergyDecay

/-! A positive Lyapunov form at every strict subgap decay exponent. The
construction remains regular at the repeated entropy eigenvalue. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Features

def shiftedTau (g : ℝ) : ℝ := 3-2*g
def shiftedD (M g : ℝ) : ℝ := M-3*g+g^2
def shiftedP (M g : ℝ) : ℝ := (M^2+shiftedD M g+(g-3)^2)/(2*shiftedTau g*shiftedD M g)
def shiftedQ (M g : ℝ) : ℝ := (M*g-g+3)/(2*shiftedTau g*shiftedD M g)
def shiftedS (M g : ℝ) : ℝ := (shiftedD M g+g^2+1)/(2*shiftedTau g*shiftedD M g)
def shiftedD0 (g : ℝ) : ℝ := 1/(2*(3-g))

theorem shifted_domain (r m g : ℝ) (_hr : r ≠ 0) (hg : g<decayGap r m) :
    0<shiftedTau g ∧ 0<shiftedD (physicalMassSq r m) g ∧ g<3/2 := by
  have hs0 := Real.sqrt_nonneg (9/4-physicalMassSq r m)
  have hs : 9/4-physicalMassSq r m≤Real.sqrt (9/4-physicalMassSq r m)^2 := by
    rw [Real.sq_sqrt']
    exact le_max_left _ _
  dsimp [decayGap] at hg
  dsimp [shiftedTau,shiftedD]
  constructor
  · linarith
  constructor
  · nlinarith [sq_nonneg (3/2-g-Real.sqrt (9/4-physicalMassSq r m))]
  · linarith

theorem shifted_positive_coefficients (M g : ℝ) (ht : 0<shiftedTau g) (hd : 0<shiftedD M g) :
    0<shiftedP M g ∧ 0<shiftedS M g := by
  unfold shiftedP shiftedS
  constructor <;> positivity

theorem shifted_determinant (M g : ℝ) (ht : shiftedTau g ≠ 0) (hd : shiftedD M g ≠ 0) :
    shiftedP M g*shiftedS M g-(shiftedQ M g)^2=
      ((M+1)^2+(shiftedTau g)^2)/(4*(shiftedTau g)^2*shiftedD M g) := by
  unfold shiftedP shiftedQ shiftedS
  field_simp
  dsimp [shiftedTau,shiftedD]
  ring

theorem shifted_determinant_pos (M g : ℝ) (ht : 0<shiftedTau g) (hd : 0<shiftedD M g) :
    0<shiftedP M g*shiftedS M g-(shiftedQ M g)^2 := by
  rw [shifted_determinant M g ht.ne' hd.ne']
  positivity

def shiftedEnergy (M g : ℝ) (y : Row4) : ℝ :=
  shiftedD0 g*(y (0,1))^2+shiftedP M g*(y (1,0))^2+
    2*shiftedQ M g*y (1,0)*y (1,1)+shiftedS M g*(y (1,1))^2

def shiftedFullEnergy (M g : ℝ) (y : Row4) : ℝ := (y (0,0))^2+shiftedEnergy M g y

def shiftedSlope (M g : ℝ) (y v : Row4) : ℝ :=
  2*shiftedD0 g*y (0,1)*v (0,1)+2*shiftedP M g*y (1,0)*v (1,0)+
    2*shiftedQ M g*(v (1,0)*y (1,1)+y (1,0)*v (1,1))+
    2*shiftedS M g*y (1,1)*v (1,1)

def shiftedForcingSquare (M g : ℝ) (v : Row4) : ℝ :=
  (shiftedD0 g*v (0,1))^2+(shiftedP M g*v (1,0)+shiftedQ M g*v (1,1))^2+
    (shiftedQ M g*v (1,0)+shiftedS M g*v (1,1))^2

def stableSquare (y : Row4) : ℝ := (y (0,1))^2+(y (1,0))^2+(y (1,1))^2

theorem shifted_completed_squares (M g : ℝ) (hP : shiftedP M g ≠ 0) (y : Row4) :
    shiftedEnergy M g y=shiftedD0 g*(y (0,1))^2+
      shiftedP M g*(y (1,0)+shiftedQ M g/shiftedP M g*y (1,1))^2+
      ((shiftedP M g*shiftedS M g-(shiftedQ M g)^2)/shiftedP M g)*(y (1,1))^2 := by
  unfold shiftedEnergy
  field_simp
  ring

theorem shiftedEnergy_nonneg (M g : ℝ) (ht : 0<shiftedTau g) (hd : 0<shiftedD M g) (y : Row4) :
    0≤ shiftedEnergy M g y := by
  have hP := (shifted_positive_coefficients M g ht hd).1
  have hdet := shifted_determinant_pos M g ht hd
  have hg3 : 0<3-g := by dsimp [shiftedTau] at ht;linarith
  rw [shifted_completed_squares M g hP.ne']
  unfold shiftedD0
  positivity

theorem shiftedFullEnergy_positive (M g : ℝ) (ht : 0<shiftedTau g) (hd : 0<shiftedD M g)
    (y : Row4) (hy : y ≠ 0) : 0<shiftedFullEnergy M g y := by
  have hP := (shifted_positive_coefficients M g ht hd).1
  have hdet := shifted_determinant_pos M g ht hd
  have hg3 : 0<3-g := by dsimp [shiftedTau] at ht;linarith
  have hD0 : 0<shiftedD0 g := by unfold shiftedD0;positivity
  have hlast : 0<(shiftedP M g*shiftedS M g-(shiftedQ M g)^2)/shiftedP M g := div_pos hdet hP
  rw [shiftedFullEnergy,shifted_completed_squares M g hP.ne']
  by_contra! hz
  have hn0 := sq_nonneg (y (0,0))
  have hn1 := mul_nonneg hD0.le (sq_nonneg (y (0,1)))
  have hn2 := mul_nonneg hP.le (sq_nonneg (y (1,0)+shiftedQ M g/shiftedP M g*y (1,1)))
  have hn3 := mul_nonneg hlast.le (sq_nonneg (y (1,1)))
  have h0 : y (0,0)=0 := by nlinarith
  have hh1 : shiftedD0 g*(y (0,1))^2=0 := by linarith
  have hh2 : shiftedP M g*(y (1,0)+shiftedQ M g/shiftedP M g*y (1,1))^2=0 := by linarith
  have hh3 : ((shiftedP M g*shiftedS M g-(shiftedQ M g)^2)/shiftedP M g)*(y (1,1))^2=0 := by linarith
  have h1 : y (0,1)=0 := by have hh := (mul_eq_zero.mp hh1).resolve_left hD0.ne';nlinarith
  have h3 : y (1,1)=0 := by have hh := (mul_eq_zero.mp hh3).resolve_left hlast.ne';nlinarith
  have h2 : y (1,0)=0 := by
    simp only [h3,mul_zero,add_zero] at hh2
    have hh := (mul_eq_zero.mp hh2).resolve_left hP.ne'
    nlinarith
  apply hy
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp_all

theorem shiftedFullEnergy_continuous (M g : ℝ) : Continuous (shiftedFullEnergy M g) := by
  unfold shiftedFullEnergy shiftedEnergy
  fun_prop

theorem shiftedFullEnergy_scaling (M g : ℝ) : QuadraticScaling (shiftedFullEnergy M g) := by
  intro c y
  simp only [shiftedFullEnergy,shiftedEnergy,Pi.smul_apply,smul_eq_mul]
  ring

theorem shiftedSlope_linear (M g : ℝ) (y u v : Row4) (c : ℝ) :
    shiftedSlope M g y (u+c • v)=shiftedSlope M g y u+c*shiftedSlope M g y v := by
  simp only [shiftedSlope,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem shifted_energy_dissipation (M g : ℝ) (ht : shiftedTau g ≠ 0)
    (hd : shiftedD M g ≠ 0) (hg3 : 3-g ≠ 0) (y : Row4) :
    shiftedSlope M g y (lateDecoupledAction M y)= -2*g*shiftedEnergy M g y-stableSquare y := by
  dsimp [shiftedSlope,shiftedEnergy,stableSquare,lateDecoupledAction,packRow,
    shiftedD0,shiftedP,shiftedQ,shiftedS]
  field_simp
  dsimp [shiftedTau,shiftedD]
  ring

theorem shifted_forcing_young (M g a : ℝ) (y v : Row4) :
    a*shiftedSlope M g y v≤ stableSquare y+a^2*shiftedForcingSquare M g v := by
  have h1 := sq_nonneg (y (0,1)-a*(shiftedD0 g*v (0,1)))
  have h2 := sq_nonneg (y (1,0)-a*(shiftedP M g*v (1,0)+shiftedQ M g*v (1,1)))
  have h3 := sq_nonneg (y (1,1)-a*(shiftedQ M g*v (1,0)+shiftedS M g*v (1,1)))
  dsimp [shiftedSlope,stableSquare,shiftedForcingSquare]
  nlinarith only [h1,h2,h3]

theorem shiftedEnergy_hasDerivAt (M g : ℝ) (y : ℝ → Row4) (v : Row4) (t : ℝ)
    (hy : HasDerivAt y v t) :
    HasDerivAt (fun s => shiftedEnergy M g (y s)) (shiftedSlope M g (y t) v) t := by
  have h0 := (hasDerivAt_pi.mp hy) (0,1)
  have h1 := (hasDerivAt_pi.mp hy) (1,0)
  have h2 := (hasDerivAt_pi.mp hy) (1,1)
  have h := ((((h0.pow 2).const_mul (shiftedD0 g)).add ((h1.pow 2).const_mul (shiftedP M g))).add
    ((h1.mul h2).const_mul (2*shiftedQ M g))).add ((h2.pow 2).const_mul (shiftedS M g))
  convert! h using 1
  · funext s
    dsimp [shiftedEnergy]
    ring
  · dsimp [shiftedSlope]
    norm_num
    ring

end Inflation.Modulation

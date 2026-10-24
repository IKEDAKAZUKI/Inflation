import Inflation.Modulation.QuadraticBounds
import Inflation.Modulation.AdjointReduction

/-! A positive Lyapunov form for the actual stable oscillator, including
its repeated-root regime. All coefficients are explicit functions of M². -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Features

noncomputable def lyapunovP (M : ℝ) : ℝ := (M^2+M+9)/(6*M)
noncomputable def lyapunovQ (M : ℝ) : ℝ := 1/(2*M)
noncomputable def lyapunovS (M : ℝ) : ℝ := (M+1)/(6*M)

def stableEnergy (M : ℝ) (y : Row4) : ℝ :=
  (y (0,1))^2+lyapunovP M*(y (1,0))^2+
    2*lyapunovQ M*y (1,0)*y (1,1)+lyapunovS M*(y (1,1))^2

def lyapunovEnergy (M : ℝ) (y : Row4) : ℝ := (y (0,0))^2+stableEnergy M y

def stableSlope (M : ℝ) (y v : Row4) : ℝ :=
  2*y (0,1)*v (0,1)+2*lyapunovP M*y (1,0)*v (1,0)+
    2*lyapunovQ M*(v (1,0)*y (1,1)+y (1,0)*v (1,1))+
    2*lyapunovS M*y (1,1)*v (1,1)

def lyapunovSlope (M : ℝ) (y v : Row4) : ℝ := 2*y (0,0)*v (0,0)+stableSlope M y v

def lateDecoupledAction (M : ℝ) (y : Row4) : Row4 :=
  packRow 0 (-3*y (0,1)) (y (1,1)) (-M*y (1,0)-3*y (1,1))

def stableDissipation (y : Row4) : ℝ := 6*(y (0,1))^2+(y (1,0))^2+(y (1,1))^2

theorem stableEnergy_completed_squares (M : ℝ) (hM : 0<M) (y : Row4) :
    stableEnergy M y=(y (0,1))^2+
      ((M+1)/(6*M))*(y (1,1)+3/(M+1)*y (1,0))^2+
      ((M^2+2*M+10)/(6*(M+1)))*(y (1,0))^2 := by
  have hM1 : M+1 ≠ 0 := by linarith
  unfold stableEnergy lyapunovP lyapunovQ lyapunovS
  field_simp
  ring

theorem stableEnergy_nonneg (M : ℝ) (hM : 0<M) (y : Row4) : 0 ≤ stableEnergy M y := by
  rw [stableEnergy_completed_squares M hM y]
  positivity

theorem lyapunovEnergy_positive (M : ℝ) (hM : 0<M) (y : Row4) (hy : y ≠ 0) :
    0<lyapunovEnergy M y := by
  rw [lyapunovEnergy,stableEnergy_completed_squares M hM y]
  have hs : 0<(M+1)/(6*M) := by positivity
  have he : 0<(M^2+2*M+10)/(6*(M+1)) := by positivity
  by_contra! hz
  have hC := mul_nonneg hs.le (sq_nonneg (y (1,1)+3/(M+1)*y (1,0)))
  have hD := mul_nonneg he.le (sq_nonneg (y (1,0)))
  have h0 : y (0,0)=0 := by
    nlinarith [sq_nonneg (y (0,0)),sq_nonneg (y (0,1))]
  have h1 : y (0,1)=0 := by
    nlinarith [sq_nonneg (y (0,0)),sq_nonneg (y (0,1))]
  have hz2 : ((M^2+2*M+10)/(6*(M+1)))*(y (1,0))^2=0 := by
    nlinarith [sq_nonneg (y (0,0)),sq_nonneg (y (0,1))]
  have h2 : y (1,0)=0 := by
    have hh := (mul_eq_zero.mp hz2).resolve_left he.ne'
    nlinarith
  have h3 : y (1,1)=0 := by
    simp only [h0,h1,h2,mul_zero,add_zero,zero_add,zero_pow (by decide : 2 ≠ 0)] at hz
    have hh : (y (1,1))^2≤0 := (mul_le_mul_iff_right₀ hs).mp (by simpa only [mul_zero] using hz)
    nlinarith [sq_nonneg (y (1,1))]
  apply hy
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> simp_all

theorem lyapunovEnergy_continuous (M : ℝ) : Continuous (lyapunovEnergy M) := by
  unfold lyapunovEnergy stableEnergy
  fun_prop

theorem lyapunovEnergy_scaling (M : ℝ) : QuadraticScaling (lyapunovEnergy M) := by
  intro c y
  simp only [lyapunovEnergy,stableEnergy,Pi.smul_apply,smul_eq_mul]
  ring

theorem stableSlope_linear (M : ℝ) (y u v : Row4) (c : ℝ) :
    stableSlope M y (u+c • v)=stableSlope M y u+c*stableSlope M y v := by
  simp only [stableSlope,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem lyapunovSlope_linear (M : ℝ) (y u v : Row4) (c : ℝ) :
    lyapunovSlope M y (u+c • v)=lyapunovSlope M y u+c*lyapunovSlope M y v := by
  simp only [lyapunovSlope,stableSlope_linear,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem stable_energy_dissipation (M : ℝ) (hM : 0<M) (y : Row4) :
    stableSlope M y (lateDecoupledAction M y)= -stableDissipation y := by
  dsimp [stableSlope,lateDecoupledAction,stableDissipation,packRow,lyapunovP,lyapunovQ,lyapunovS]
  field_simp
  ring

theorem total_energy_dissipation (M : ℝ) (hM : 0<M) (y : Row4) :
    lyapunovSlope M y (lateDecoupledAction M y)= -stableDissipation y := by
  rw [lyapunovSlope]
  change 2*y (0,0)*0+stableSlope M y (lateDecoupledAction M y)=_
  rw [mul_zero,zero_add,stable_energy_dissipation M hM]

theorem stableEnergy_hasDerivAt (M : ℝ) (y : ℝ → Row4) (v : Row4) (t : ℝ)
    (hy : HasDerivAt y v t) : HasDerivAt (fun s => stableEnergy M (y s)) (stableSlope M (y t) v) t := by
  have h0 := (hasDerivAt_pi.1 hy) (0,1)
  have h1 := (hasDerivAt_pi.1 hy) (1,0)
  have h2 := (hasDerivAt_pi.1 hy) (1,1)
  have h := (((h0.pow 2).add ((h1.pow 2).const_mul (lyapunovP M))).add
    ((h1.mul h2).const_mul (2*lyapunovQ M))).add ((h2.pow 2).const_mul (lyapunovS M))
  convert! h using 1
  · funext u
    dsimp [stableEnergy]
    ring
  · dsimp [stableSlope]
    norm_num
    ring

theorem lyapunovEnergy_hasDerivAt (M : ℝ) (y : ℝ → Row4) (v : Row4) (t : ℝ)
    (hy : HasDerivAt y v t) : HasDerivAt (fun s => lyapunovEnergy M (y s)) (lyapunovSlope M (y t) v) t := by
  have h0 := ((hasDerivAt_pi.1 hy) (0,0)).pow 2
  convert! h0.add (stableEnergy_hasDerivAt M y v t hy) using 1
  dsimp [lyapunovSlope]
  ring

end Inflation.Modulation

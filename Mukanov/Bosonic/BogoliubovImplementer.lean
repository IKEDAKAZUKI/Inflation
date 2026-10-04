import Mukanov.Bosonic.OneModeSqueezing
import Mukanov.Bosonic.BogoliubovPhases

/-! Construct every one-mode Bogoliubov Hilbert unitary on the original Fock
space from two number phases and the proved actual single-mode squeeze.
The branch v=0 is an actual phase rotation, including identity. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Mukanov.Bosonic
open InnerProductSpace

lemma bogoliubov_zero_norm (u v : ℂ) (h : ‖u‖^2-‖v‖^2=1) (hv : v=0) : ‖u‖=1 := by
  rw [hv, norm_zero] at h
  nlinarith [norm_nonneg u]

def bogoliubovUnitary (u v : ℂ) (h : ‖u‖^2-‖v‖^2=1) : OneFockUnitary :=
  if hv : v=0 then onePhaseUnitary u (bogoliubov_zero_norm u v h hv)
  else
    ((onePhaseUnitary (bogoliubovSecondPhase u v) (bogoliubov_second_norm u v h hv)).trans
      (hyperbolicOneUnitary ‖u‖ ‖v‖ (bogoliubov_normal_bounds u v h).1 (norm_nonneg v))).trans
        (onePhaseUnitary (bogoliubovFirstPhase u v) (bogoliubov_first_norm u v h hv))

/-- The full actual bounded law has only the scalar symplectic condition as input. -/
theorem bogoliubov_unitary_amplitude (u v : ℂ) (h : ‖u‖^2-‖v‖^2=1) :
    OneAmplitudeLaw (bogoliubovUnitary u v h) (fun a => u*a+v*star a) := by
  unfold bogoliubovUnitary
  split_ifs with hv
  · simpa only [hv, zero_mul, add_zero] using one_phase_amplitude u (bogoliubov_zero_norm u v h hv)
  · let p := bogoliubovFirstPhase u v
    let q := bogoliubovSecondPhase u v
    let Up := onePhaseUnitary p (bogoliubov_first_norm u v h hv)
    let Uq := onePhaseUnitary q (bogoliubov_second_norm u v h hv)
    let H := hyperbolicOneUnitary ‖u‖ ‖v‖ (bogoliubov_normal_bounds u v h).1 (norm_nonneg v)
    have hp : OneAmplitudeLaw Up (fun a => p*a) := one_phase_amplitude p _
    have hq : OneAmplitudeLaw Uq (fun a => q*a) := one_phase_amplitude q _
    have hH : OneAmplitudeLaw H (fun a => (‖u‖:ℂ)*a-(‖v‖:ℂ)*star a) :=
      hyperbolic_one_amplitude ‖u‖ ‖v‖ (bogoliubov_normal_bounds u v h).1 (norm_nonneg v) h
    have hu := one_amplitude_comp Up (Uq.trans H) _ _ hp (one_amplitude_comp H Uq _ _ hH hq)
    obtain ⟨h1,h2⟩ := bogoliubov_phase_coefficients u v h hv
    have he (a : ℂ) : q*((‖u‖:ℂ)*(p*a)-(‖v‖:ℂ)*star (p*a)) = u*a+v*star a := by
      simp only [star_mul]
      change (‖u‖:ℂ)*q*p=u at h1
      change -(‖v‖:ℂ)*q*star p=v at h2
      linear_combination a*h1 + star a*h2
    intro a x
    have hx := hu a x
    dsimp only at hx
    rw [he] at hx
    exact hx

end Mukanov.Bosonic

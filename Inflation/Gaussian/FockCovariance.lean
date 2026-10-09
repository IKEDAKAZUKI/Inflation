import Inflation.Bosonic.TMSVPhaseCutoff
import Inflation.Gaussian.TMSVCovariance

/-! Actual operator-to-source-matrix correspondences. The input and the
constructed number-phase channel output refer to the same Fock density and
actual quadrature domain witnesses. General noisy Gaussian output/Weyl and
non-isotropic Hamiltonian unitary realization are not assumed here. -/
namespace Inflation
open Filter Topology InnerProductSpace Bosonic
open scoped ComplexOrder ENNReal CStarAlgebra NonUnitalContinuousFunctionalCalculus

/-- Connect all actual input quadratic-form moments to the EXISTING source
matrix, instead of declaring the covariance to equal that matrix. -/
theorem actual_tmsv_covariance_eq_source {n : ℝ} (hn : 0<n) :
    tmsvActualCovariance n=tmsvCovariance n := by
  funext i j
  rw [tmsv_actual_covariance_entries hn]
  rcases i with ⟨i,a⟩
  rcases j with ⟨j,b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    norm_num [tmsvCovariance,tmsvV,tmsvC,tmsvZ,Mat2.ofEntries,Matrix.one_apply]

theorem source_tmsv_operator_covariance {n : ℝ} (hn : 0<n) :
    HasPureFockCovariance (sourceTMSV n hn).operator (tmsvCovariance n) := by
  rw [← actual_tmsv_covariance_eq_source hn]
  exact source_tmsv_actual_covariance hn

/-- A positive oscillator reference Hamiltonian is evaluated by its actual
quadratic-form images. This is not the instantaneous coupled Hamiltonian. -/
noncomputable def sourceTMSVOscillatorEnergy (n omega : ℝ) : ℝ :=
  (omega/2)*((inner ℂ (tmsvQuadratureVector n (0,0)) (tmsvQuadratureVector n (0,0))).re+
    (inner ℂ (tmsvQuadratureVector n (0,1)) (tmsvQuadratureVector n (0,1))).re)

theorem source_tmsv_isotropic_excitation_energy {n omega : ℝ} (hn : 0<n) (homega : 0<omega) :
    sourceTMSVOscillatorEnergy n omega-omega/2=n*omega := by
  change (omega/2)*(tmsvActualCovariance n (0,0) (0,0)+tmsvActualCovariance n (0,1) (0,1))-omega/2=n*omega
  rw [actual_tmsv_covariance_eq_source hn]
  norm_num [tmsvCovariance,tmsvV]
  ring

/-- The actual number-phase action has this source-system response matrix. -/
def fockPhaseResponse (z : ℂ) : Mat2 := !![z.re,-z.im;z.im,z.re]

lemma fock_phase_response_orthogonal (z : ℂ) (hz : ‖z‖=1) :
    fockPhaseResponse z*(fockPhaseResponse z).transpose=1 := by
  have hs : z.re^2+z.im^2=1 := by
    have hh := Complex.sq_norm z
    simpa [Complex.normSq_apply,hz,pow_two] using hh.symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fockPhaseResponse,Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply,Mat2.transpose,Mat2.ofEntries] <;> nlinarith

/-- Literal one-sided source output formula with X as derived above and Y=0. -/
noncomputable def fockPhaseSourceOutputCovariance (n : ℝ) (z : ℂ) : Mat4 :=
  fun i j=>if i.1=0 then
    if j.1=0 then ((tmsvV n) • (fockPhaseResponse z*(fockPhaseResponse z).transpose)) i.2 j.2
    else ((tmsvC n) • (fockPhaseResponse z*tmsvZ)) i.2 j.2
  else if j.1=0 then ((tmsvC n) • (tmsvZ*(fockPhaseResponse z).transpose)) i.2 j.2
    else ((tmsvV n) • (1:Mat2)) i.2 j.2

theorem actual_phase_output_covariance_eq_source {n : ℝ} (hn : 0<n)
    (z : ℂ) (hz : ‖z‖=1) :
    tmsvPhaseActualCovariance n z hz=fockPhaseSourceOutputCovariance n z := by
  funext i j
  rw [tmsv_phase_actual_covariance_entries hn z hz]
  unfold fockPhaseSourceOutputCovariance
  rw [fock_phase_response_orthogonal z hz]
  rcases i with ⟨i,a⟩
  rcases j with ⟨j,b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    norm_num [tmsvV,tmsvC,tmsvZ,Mat2.ofEntries,Mat2.transpose,fockPhaseResponse,Matrix.mul_apply,
      Fin.sum_univ_two,Matrix.transpose_apply,Matrix.one_apply,Matrix.vecMul,dotProduct] <;> ring

/-- The actual channel output density has the literal source output matrix. -/
theorem source_tmsv_actual_phase_output (n : ℝ) (hn : 0<n) (z : ℂ) (hz : ‖z‖=1) :
    HasPureFockCovariance (tmsvPhaseOutput n hn z hz).operator (fockPhaseSourceOutputCovariance n z) ∧
    HasReferencePartialTranspose (tmsvPhaseOutput n hn z hz).operator (tmsvPhaseOutputPT n z hz) ∧
    IsFockTraceClass (tmsvPhaseOutputPT n z hz) ∧
    fockTraceNorm (tmsvPhaseOutputPT n z hz)=(1+tmsvParameter n)/(1-tmsvParameter n) := by
  have h := tmsv_phase_output_PT n hn z hz
  refine ⟨?_,tmsv_phase_PT_via_two_limits n hn z hz,h.2.2.1,h.2.2.2.2.2.1⟩
  rw [← actual_phase_output_covariance_eq_source hn z hz]
  exact tmsv_phase_actual_output_covariance n hn z hz

end Inflation

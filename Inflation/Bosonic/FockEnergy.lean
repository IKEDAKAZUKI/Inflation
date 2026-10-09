import Inflation.Bosonic.HilbertSchmidtRows

/-! Finite oscillator energy is a weighted summability domain. Trace-class
alone is not a substitute for second moments of unbounded quadratures. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

def fockDiagonal {ι : Type*} (rho : FockOperator ι) (p : ι) : ℝ :=
  (inner ℂ (ket p) (rho (ket p))).re

def fockEnergyWeight (p : ℕ × ℕ) : ℝ := p.1+p.2+1

def HasFiniteFockEnergy (rho : FockOperator (ℕ × ℕ)) : Prop :=
  Summable (fun p=>fockEnergyWeight p*fockDiagonal rho p)

lemma fock_diagonal_nonneg {ι : Type*} {rho : FockOperator ι} (h : 0≤rho) (p : ι) :
    0≤fockDiagonal rho p :=
  ((ContinuousLinearMap.nonneg_iff_isPositive _).mp h).re_inner_nonneg_right (ket p)

lemma fock_energy_weight_nonneg (p : ℕ × ℕ) : 0≤fockEnergyWeight p := by
  unfold fockEnergyWeight; positivity

lemma density_sqrt_column_square {ι : Type*} {rho : FockOperator ι} (h : 0≤rho) (p : ι) :
    ‖CFC.sqrt rho (ket p)‖^2=fockDiagonal rho p := by
  simp only [fockDiagonal,positive_inner_sqrt rho h,Complex.ofReal_re]
lemma density_sqrt_row_pair {ι : Type*} {rho : FockOperator ι} (p : ι)
    (x : FockSpace ι) : inner ℂ (CFC.sqrt rho (ket p)) x=CFC.sqrt rho x p := by
  have hq : (CFC.sqrt rho).adjoint=CFC.sqrt rho := (CFC.sqrt_nonneg rho).isSelfAdjoint
  nth_rw 1 [← hq]
  rw [ContinuousLinearMap.adjoint_inner_left,ket_inner]

lemma finite_energy_sqrt_columns {rho : FockOperator (ℕ × ℕ)} (hp : 0≤rho)
    (he : HasFiniteFockEnergy rho) :
    Summable (fun p=>fockEnergyWeight p*‖CFC.sqrt rho (ket p)‖^2) := by
  simpa only [HasFiniteFockEnergy,density_sqrt_column_square hp] using he

/-- The same manuscript input has actual weighted energy 2n+1. -/
theorem source_tmsv_energy_sum (n : ℝ) (hn : 0<n) :
    HasSum (fun p=>fockEnergyWeight p*fockDiagonal (sourceTMSV n hn).operator p) (2*n+1) := by
  have hnum := source_tmsv_both_number_moments n hn
  have htr := Complex.reCLM.hasSum (positive_trace_diagonal_summable _
    (sourceTMSV n hn).positive (sourceTMSV n hn).traceClass).hasSum
  have htrace : HasSum (fun p=>fockDiagonal (sourceTMSV n hn).operator p) 1 := by
    change HasSum (fun p=>fockDiagonal (sourceTMSV n hn).operator p)
      (fockTrace (sourceTMSV n hn).operator).re at htr
    simpa only [(sourceTMSV n hn).trace_one,Complex.one_re] using htr
  have hs := (hnum.1.add hnum.2).add htrace
  change HasSum (fun p=>(p.1:ℝ)*fockDiagonal (sourceTMSV n hn).operator p+
    (p.2:ℝ)*fockDiagonal (sourceTMSV n hn).operator p+
    fockDiagonal (sourceTMSV n hn).operator p) (n+n+1) at hs
  convert! hs using 1
  · funext p; unfold fockEnergyWeight; ring
  · ring
/-- Diagonal preservation transfers spectral number weights. This does not
assert a continuous PT map or finite moments for arbitrary trace-class states. -/
theorem reference_pt_finite_energy {rho T : FockOperator (ℕ × ℕ)}
    (hPT : HasReferencePartialTranspose rho T) : HasFiniteFockEnergy T ↔ HasFiniteFockEnergy rho := by
  have hd : ∀ p : ℕ × ℕ,fockDiagonal T p=fockDiagonal rho p := by
    intro p
    exact congrArg Complex.re (hPT p.1 p.1 p.2 p.2)
  simp only [HasFiniteFockEnergy,hd]

theorem reference_pt_number_moment {rho T : FockOperator (ℕ × ℕ)}
    (hPT : HasReferencePartialTranspose rho T) (side : Bool) (n : ℝ) :
    HasFockNumberMoment T side n ↔ HasFockNumberMoment rho side n := by
  have hd : ∀ p : ℕ × ℕ,(inner ℂ (ket p) (T (ket p))).re=(inner ℂ (ket p) (rho (ket p))).re := by
    intro p
    exact congrArg Complex.re (hPT p.1 p.1 p.2 p.2)
  simp only [HasFockNumberMoment,hd]

end Inflation.Bosonic

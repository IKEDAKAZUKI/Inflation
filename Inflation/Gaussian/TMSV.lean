import Inflation.Gaussian.EntanglementBreaking
import Inflation.Gaussian.TMSVCovariance

namespace Inflation

open scoped ComplexOrder
open OneModeGaussianData

/-- Finite-energy TMSV PPT threshold after passage through a one-mode
Gaussian channel.  This is only the scalar invariant threshold; quantum-state logarithmic
negativity and separability are separate semantic obligations. -/
def FiniteEnergyTMSVPPTThreshold (Φ : OneModeGaussianData) : Prop :=
  GaussianPPTScalar Φ

/-- Proposition 3 at the scalar Gaussian/PPT layer: under complete
positivity, the scalar TMSV PPT threshold coincides with
the Gaussian entanglement-breaking threshold. -/
theorem finite_energy_tmsv_ppt_threshold_iff_gaussianEB
    (Φ : OneModeGaussianData)
    (hCP : Φ.CPScalar) :
    FiniteEnergyTMSVPPTThreshold Φ ↔ Φ.GaussianEBScalar := by
  unfold FiniteEnergyTMSVPPTThreshold
  constructor
  · intro hPPT
    exact (cp_and_ppt_iff_gaussianEB Φ).mp ⟨hCP, hPPT⟩
  · intro hEB
    exact ((cp_and_ppt_iff_gaussianEB Φ).mpr hEB).2

/-- For positive finite TMSV energy, the actual Schur-complement PSD condition
is equivalent to the Gaussian EB scalar threshold once the channel is physical
and `Y` lies on the PSD noise cone. -/
theorem finite_energy_tmsv_schur_psd_iff_gaussianEB
    (Φ : GaussianChannel1)
    (hCP : Φ.Physical)
    {n : ℝ} (hn : 0 < n) :
    (tmsvPPTSchur Φ.toOneModeGaussianData n).PosSemidef ↔
      Φ.toOneModeGaussianData.GaussianEBScalar := by
  rw [tmsv_ppt_schur_eq_plusDefectMatrix Φ.toOneModeGaussianData hn]
  constructor
  · intro hPPT
    have hs := plusDefectPSD_implies_PPTScalar Φ hPPT
    exact (cp_and_ppt_iff_gaussianEB Φ.toOneModeGaussianData).mp
      ⟨GaussianChannel1.physical_implies_CPScalar Φ hCP, hs⟩
  · intro hEB
    have hs := ((cp_and_ppt_iff_gaussianEB Φ.toOneModeGaussianData).mpr hEB).2
    exact noisePSD_PPTScalar_implies_plusDefectPSD Φ
      (GaussianChannel1.physical_implies_noisePSD Φ hCP) hs


end Inflation

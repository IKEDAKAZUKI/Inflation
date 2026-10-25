import Inflation.Modulation.ComplexCoulombRow
import Inflation.Modulation.FourierUVLimits

/-! Identification of the same endpoint coefficient with the two physical
Coulomb amplitudes. All identities hold for both signs of the turn rate. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open ComplexConjugate

theorem physicalLeadingMinus_endpoint (r m x : ℝ) (hr : r ≠ 0) :
    unitPhase x*(legendreEndpointCoefficient r (physicalMassSq r m)*endpointOscillation (r/2) x)=
      -(r : ℂ)*physicalLeadingMinus r m x := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  unfold physicalLeadingMinus connectionMinus endpointOscillation
  rw [show Real.pi*(r/2)/2=Real.pi*r/4 by ring]
  simp only [neg_div]
  field_simp

theorem physicalLeadingPlus_endpoint (r m x : ℝ) (hr : r ≠ 0) :
    unitPhase x*(conj (legendreEndpointCoefficient r (physicalMassSq r m))*endpointOscillation (-r/2) x)=
      (r : ℂ)*physicalLeadingPlus r m x := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  unfold physicalLeadingPlus connectionPlus endpointOscillation
  rw [show Real.pi*(-r/2)/2= -Real.pi*r/4 by ring]
  rw [show (1+Complex.I*(-r/2 : ℝ) : ℂ)=1-Complex.I*(r/2 : ℝ) by push_cast;ring]
  simp only [neg_div,neg_neg]
  field_simp

theorem physical_leading_gamma_relations (r m x : ℝ) (hr : r ≠ 0) :
    unitPhase x*pairedGammaLeading r (physicalMassSq r m) 0 x=
      -Complex.I*(r : ℂ)*(physicalLeadingPlus r m x-physicalLeadingMinus r m x) ∧
    unitPhase x*pairedGammaLeading r (physicalMassSq r m) 1 x=
      -(r : ℂ)*(physicalLeadingPlus r m x-physicalLeadingMinus r m x)+
        Complex.I*((r : ℂ)^2/2)*(physicalLeadingPlus r m x+physicalLeadingMinus r m x) := by
  have hU := physicalLeadingMinus_endpoint r m x hr
  have hV := physicalLeadingPlus_endpoint r m x hr
  constructor
  · unfold pairedGammaLeading
    rw [gammaLeading_zero,gammaLeading_zero]
    linear_combination -Complex.I*hU-Complex.I*hV
  · unfold pairedGammaLeading
    rw [gammaLeading_one,gammaLeading_one]
    push_cast
    linear_combination -(1+Complex.I*((r : ℂ)/2))*hU-(1-Complex.I*((r : ℂ)/2))*hV

theorem physical_leading_real_identities (r m x : ℝ) (hr : r ≠ 0) :
    (4*(unitPhase x*pairedGammaLeading r (physicalMassSq r m) 1 x).im+
       4*(Complex.I*unitPhase x*pairedGammaLeading r (physicalMassSq r m) 0 x).im)/r^2=
      physicalLeadingRow r m x (0,0) ∧
    (4*(Complex.I*unitPhase x*pairedGammaLeading r (physicalMassSq r m) 1 x).im+
       8*(Complex.I^2*unitPhase x*pairedGammaLeading r (physicalMassSq r m) 0 x).im+
       4*(unitPhase x*pairedGammaLeading r (physicalMassSq r m) 0 x).im)/r^2=
      -physicalLeadingRow r m x (0,1) ∧
    -(2*(Complex.I*unitPhase x*pairedGammaLeading r (physicalMassSq r m) 0 x).im)/r=
      physicalLeadingRow r m x (1,0) ∧
    -(2*(unitPhase x*pairedGammaLeading r (physicalMassSq r m) 0 x).im)/r=
      physicalLeadingRow r m x (1,1) := by
  obtain ⟨h0,h1⟩ := physical_leading_gamma_relations r m x hr
  simp only [mul_assoc] at h0 h1 ⊢
  rw [h0,h1]
  dsimp [physicalLeadingRow,complexCoulombRow,packRow]
  norm_num [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,pow_two]
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    ring
  constructor <;> field_simp ; ring

end Inflation.Modulation

import Inflation.Modulation.ConnectionAmplitudes

/-! The actual Fourier-constructed adjoint has the Coulomb leading row with
its own endpoint coefficient. No convergence of the oscillating phases is used. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Filter Topology Features

theorem actualAdjoint_leading_limit (r m : ℝ) (hr : r ≠ 0) :
    Tendsto (fun x => actualAdjoint r m x-physicalLeadingRow r m x) atTop (𝓝 (0 : Row4)) := by
  have hs0 := physicalFourierJet_scaled_asymptotic r m hr 0 (by omega)
  have hs1 := physicalFourierJet_scaled_asymptotic r m hr 1 (by omega)
  have hs2 := physicalFourierJet_scaled_asymptotic r m hr 2 (by omega)
  have hz0 := physicalFourierJet_uv_zero r m hr 0 (by omega)
  have hz1 := physicalFourierJet_uv_zero r m hr 1 (by omega)
  obtain ⟨hw0,hw1⟩ := physicalFourierJet_weighted_asymptotics r m hr
  have ha : Tendsto (fun x => adjointCurvature r m x-physicalLeadingRow r m x (0,0))
      atTop (𝓝 (0 : ℝ)) := by
    have h := ((hw0.add (hs1.const_mul 2)).add
      (hz0.const_mul (physicalMassSq r m-2))).div_const (r^2)
    convert! h using 1
    · funext x
      rw [← (physical_leading_real_identities r m x hr).1]
      dsimp [adjointCurvature,legendreTransformValue]
      simp only [pow_one]
      ring
    · simp
  have ha1 : Tendsto (fun x => adjointCurvatureFirst r m x+physicalLeadingRow r m x (0,1))
      atTop (𝓝 (0 : ℝ)) := by
    have h := (((hw1.add (hs2.const_mul 4)).add (hs0.const_mul 2)).add
      (hz1.const_mul (physicalMassSq r m))).div_const (r^2)
    convert! h using 1
    · funext x
      have he := (physical_leading_real_identities r m x hr).2.1
      have hv : physicalLeadingRow r m x (0,1)=
          -((4*(Complex.I*unitPhase x*pairedGammaLeading r (physicalMassSq r m) 1 x).im+
            8*(Complex.I^2*unitPhase x*pairedGammaLeading r (physicalMassSq r m) 0 x).im+
            4*(unitPhase x*pairedGammaLeading r (physicalMassSq r m) 0 x).im)/r^2) := by linarith
      rw [hv]
      dsimp [adjointCurvatureFirst]
      simp only [pow_zero,one_mul]
      ring
    · simp
  obtain ⟨C,hC⟩ := physicalLeadingRow_bounded r m
  have ha0 := approx_div_real_zero (adjointCurvature r m)
    (fun x => physicalLeadingRow r m x (0,0)) C ha (fun x => hC x (0,0))
  have hb : Tendsto (fun x => adjointCurvature r m x/x-adjointCurvatureFirst r m x-
      physicalLeadingRow r m x (0,1)) atTop (𝓝 (0 : ℝ)) := by
    convert! ha0.sub ha1 using 1
    · funext x
      ring
    · simp
  have hd : Tendsto (fun x => adjointEntropy r m x-physicalLeadingRow r m x (1,1))
      atTop (𝓝 (0 : ℝ)) := by
    have h := hs0.neg.div_const r
    convert! h using 1
    · funext x
      rw [← (physical_leading_real_identities r m x hr).2.2.2]
      dsimp [adjointEntropy]
      simp only [pow_zero,one_mul]
      ring
    · simp
  have hc : Tendsto (fun x => adjointEntropyFirst r m x+adjointEntropy r m x/x-
      physicalLeadingRow r m x (1,0)) atTop (𝓝 (0 : ℝ)) := by
    have h := ((hz0.const_mul 2).add hs1).neg.div_const r
    have hh : Tendsto (fun x => -(2*physicalFourierJet r m 0 x+x*physicalFourierJet r m 1 x)/r-
        physicalLeadingRow r m x (1,0)) atTop (𝓝 (0 : ℝ)) := by
      convert! h using 1
      · funext x
        rw [← (physical_leading_real_identities r m x hr).2.2.1]
        simp only [pow_one]
        ring
      · simp
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx0 := hx.ne'
    dsimp [adjointEntropy,adjointEntropyFirst]
    field_simp
    ring
  apply tendsto_pi_nhds.mpr
  rintro ⟨i,j⟩
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact hc
  · exact hd

theorem actualAdjoint_gram_limits (r m : ℝ) (hr : r ≠ 0) :
    Tendsto (fun x => rowMass (actualAdjoint r m x)) atTop
      (𝓝 (8*(‖connectionPlus (legendreEndpointCoefficient r (physicalMassSq r m)) r‖^2+
        ‖connectionMinus (legendreEndpointCoefficient r (physicalMassSq r m)) r‖^2))) ∧
    Tendsto (fun x => rowDet (actualAdjoint r m x)) atTop
      (𝓝 (4*(‖connectionPlus (legendreEndpointCoefficient r (physicalMassSq r m)) r‖^2-
        ‖connectionMinus (legendreEndpointCoefficient r (physicalMassSq r m)) r‖^2))) := by
  obtain ⟨C,hC⟩ := physicalLeadingRow_bounded r m
  exact gram_limits_of_row_approximation (actualAdjoint r m) (physicalLeadingRow r m) C _ _
    (actualAdjoint_leading_limit r m hr) hC
    (fun x => (physicalLeadingRow_gram r m x).1)
    (fun x => (physicalLeadingRow_gram r m x).2)

end Inflation.Modulation

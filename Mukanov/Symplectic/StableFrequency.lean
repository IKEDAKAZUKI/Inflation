import Mukanov.Symplectic.SpectrumInvariants

/-! Cancellation-free evaluation of the ORIGINAL smaller symplectic frequency.
The same positive covariance and coincident-root domain are retained. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Sp4

theorem stable_quadratic_smaller_root (delta d : ℝ)
    (hd : 0<delta) (hdisc : 0 ≤ delta^2-4*d) :
    (delta-Real.sqrt (delta^2-4*d))/2=
      2*d/(delta+Real.sqrt (delta^2-4*d)) := by
  have hs := Real.sq_sqrt hdisc
  have hden : delta+Real.sqrt (delta^2-4*d) ≠ 0 :=
    (add_pos_of_pos_of_nonneg hd (Real.sqrt_nonneg _)).ne'
  apply (eq_div_iff hden).mpr
  nlinarith

theorem positive_covariance_delta (V : Phase) (hV : V.PosDef) : 0<symplecticDelta V := by
  obtain ⟨nu,mu,S,hn,hm,hS,hD⟩ := original_two_mode_williamson V hV
  rw [williamson_original_delta V S nu mu hS hD]
  exact add_pos (sq_pos_of_pos hn) (sq_pos_of_pos hm)

theorem smallest_frequency_stable (V : Phase) (hV : V.PosDef) :
    smallestSymplecticFrequency V=
      Real.sqrt (2*Matrix.det V/(symplecticDelta V+
        Real.sqrt ((symplecticDelta V)^2-4*Matrix.det V))) := by
  unfold smallestSymplecticFrequency
  rw [stable_quadratic_smaller_root _ _ (positive_covariance_delta V hV)
    (original_positive_symplectic_frequencies V hV).2.2]

theorem stable_frequency_denominator_positive (V : Phase) (hV : V.PosDef) :
    0<symplecticDelta V+Real.sqrt ((symplecticDelta V)^2-4*Matrix.det V) :=
  add_pos_of_pos_of_nonneg (positive_covariance_delta V hV) (Real.sqrt_nonneg _)

/-- Repeated frequencies retain a strictly positive rationalized denominator. -/
theorem stable_repeated_frequency (nu : ℝ) (hn : 0<nu) :
    Real.sqrt (2*(nu^2)^2/(2*nu^2+Real.sqrt ((2*nu^2)^2-4*(nu^2)^2)))=nu := by
  have hz : (2*nu^2)^2-4*(nu^2)^2=0 := by ring
  rw [hz,Real.sqrt_zero,add_zero]
  have hq : 2*(nu^2)^2/(2*nu^2)=nu^2 := by field_simp <;> ring
  rw [hq,Real.sqrt_sq_eq_abs,abs_of_pos hn]

end Mukanov.Sp4

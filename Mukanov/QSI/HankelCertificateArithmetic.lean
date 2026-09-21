import Mukanov.QSI.RationalElementary
import Mukanov.QSI.GammaTruncation
import Mukanov.QSI.BesselTruncation

namespace Mukanov

lemma rationalBound_div_shift_pos {a b x c k l u : ℝ} (hx : RationalBound a b x)
    (ha : 0 < a+k) (hc : 0 ≤ c) (hl : l ≤ c/(b+k)) (hu : c/(a+k) ≤ u) :
    RationalBound l u (c/(x+k)) := by
  have hxpos : 0 < x+k := by linarith only [hx.1,ha]
  constructor
  · exact hl.trans (div_le_div_of_nonneg_left hc hxpos (by linarith only [hx.2]))
  · exact (div_le_div_of_nonneg_left hc ha (by linarith only [hx.1])).trans hu

lemma rationalBound_div_shift_neg {a b x c k l u : ℝ} (hx : RationalBound a b x)
    (ha : 0 < a+k) (hc : c ≤ 0) (hl : l ≤ c/(a+k)) (hu : c/(b+k) ≤ u) :
    RationalBound l u (c/(x+k)) := by
  have h := rationalBound_div_shift_pos hx ha (neg_nonneg.mpr hc)
    (l := -u) (u := -l) (by rw [neg_div]; linarith only [hu])
    (by rw [neg_div]; linarith only [hl])
  rw [neg_div] at h
  constructor <;> linarith only [h.1,h.2]

noncomputable def gammaPartial (a : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (-(32:ℝ))^k/((k.factorial : ℝ)*(a+k))

@[simp] lemma gammaPartial_zero (a : ℝ) : gammaPartial a 0=0 := by simp [gammaPartial]

lemma gammaPartial_succ (a : ℝ) (n : ℕ) :
    gammaPartial a (n+1)=gammaPartial a n+((-(32:ℝ))^n/(n.factorial : ℝ))/(a+n) := by
  simp only [gammaPartial,Finset.sum_range_succ,div_mul_eq_div_div]

lemma gammaFiniteApprox_partial (a : ℝ) : gammaFiniteApprox 32 128 a=(32:ℝ)^a*gammaPartial a 128 := rfl

noncomputable def besselPartial (a x : ℝ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, real0F1Term a x k

@[simp] lemma besselPartial_zero (a x : ℝ) : besselPartial a x 0=0 := by simp [besselPartial]

lemma besselPartial_succ (a x : ℝ) (n : ℕ) :
    besselPartial a x (n+1)=besselPartial a x n+real0F1Term a x n := by simp [besselPartial,Finset.sum_range_succ]

lemma real0F1Term_initial_Gamma (a x : ℝ) : real0F1Term a x 0=1/Real.Gamma a := by simp [one_div]

lemma real_Gamma_reciprocal_recurrence (a : ℝ) :
    (Real.Gamma a)⁻¹=a*(Real.Gamma (a+1))⁻¹ := by
  have h := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (a:ℂ)
  have he : (a:ℂ)+1=((a+1:ℝ):ℂ) := by push_cast; rfl
  rw [he,Complex.Gamma_ofReal,Complex.Gamma_ofReal] at h
  exact_mod_cast h

end Mukanov

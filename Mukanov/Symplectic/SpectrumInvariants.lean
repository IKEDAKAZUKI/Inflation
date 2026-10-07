import Mukanov.Symplectic.Williamson
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The two positive Williamson frequencies are identified by invariants of the
original real covariance. The square-root formula includes coincident roots. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Sp4

 def symplecticDelta (V : Phase) : ℝ := -Matrix.trace (omega4*V*omega4*V)/2
 def smallestSymplecticFrequency (V : Phase) : ℝ :=
  Real.sqrt ((symplecticDelta V-Real.sqrt ((symplecticDelta V)^2-4*Matrix.det V))/2)
 def largestSymplecticFrequency (V : Phase) : ℝ :=
  Real.sqrt ((symplecticDelta V+Real.sqrt ((symplecticDelta V)^2-4*Matrix.det V))/2)

 theorem paired_diagonal_det (nu mu : ℝ) :
    Matrix.det (pairedDiagonal nu mu)=(nu*mu)^2 := by
  simp [pairedDiagonal,Matrix.det_diagonal,Fintype.prod_prod_type,Fin.prod_univ_two]
  ring

 theorem paired_diagonal_skew_trace (nu mu : ℝ) :
    Matrix.trace (omega4*pairedDiagonal nu mu*omega4*pairedDiagonal nu mu)=
      -2*(nu^2+mu^2) := by
  simp [Matrix.trace,Matrix.mul_apply,omega4,Mat2.omega,pairedDiagonal,
    Fintype.sum_prod_type,Fin.sum_univ_two]
  ring

 theorem original_symplectic_det_square (S : Phase) (hS : S*omega4*S.transpose=omega4) :
    (Matrix.det S)^2=1 := by
  have hd := congrArg Matrix.det hS
  simp only [Matrix.det_mul,Matrix.det_transpose] at hd
  apply mul_right_cancel₀ original_omega_det_nonzero
  simpa only [pow_two,mul_assoc,mul_comm,mul_left_comm,one_mul,mul_one] using hd

 theorem williamson_original_determinant (V S : Phase) (nu mu : ℝ)
    (hS : S*omega4*S.transpose=omega4)
    (hD : S*pairedDiagonal nu mu*S.transpose=V) : Matrix.det V=(nu*mu)^2 := by
  rw [← hD,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  calc
    _ = (Matrix.det S)^2*Matrix.det (pairedDiagonal nu mu) := by ring
    _ = _ := by rw [original_symplectic_det_square S hS,one_mul,paired_diagonal_det]

 theorem williamson_original_delta (V S : Phase) (nu mu : ℝ)
    (hS : S*omega4*S.transpose=omega4)
    (hD : S*pairedDiagonal nu mu*S.transpose=V) : symplecticDelta V=nu^2+mu^2 := by
  have ht := symplectic_transpose_law S hS
  have htrace : Matrix.trace (omega4*V*omega4*V)=
      Matrix.trace (omega4*pairedDiagonal nu mu*omega4*pairedDiagonal nu mu) := by
    rw [← hD]
    calc
      _ = Matrix.trace ((omega4*S*pairedDiagonal nu mu*S.transpose*omega4*S*pairedDiagonal nu mu)*S.transpose) := by
        congr 1
        noncomm_ring
      _ = Matrix.trace (S.transpose*(omega4*S*pairedDiagonal nu mu*S.transpose*omega4*S*pairedDiagonal nu mu)) :=
        Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((S.transpose*omega4*S)*pairedDiagonal nu mu*
          (S.transpose*omega4*S)*pairedDiagonal nu mu) := by
        congr 1
        noncomm_ring
      _ = _ := by rw [ht]
  rw [symplecticDelta,htrace,paired_diagonal_skew_trace]
  ring

 theorem positive_pair_discriminant (nu mu : ℝ) :
    (nu^2+mu^2)^2-4*(nu*mu)^2=(nu^2-mu^2)^2 := by ring

/-- The smaller computed root is exactly the smaller positive Williamson frequency. -/
 theorem williamson_smallest_frequency (V S : Phase) (nu mu : ℝ)
    (hn : 0 < nu) (hm : 0 < mu) (hS : S*omega4*S.transpose=omega4)
    (hD : S*pairedDiagonal nu mu*S.transpose=V) :
    smallestSymplecticFrequency V=min nu mu := by
  rw [smallestSymplecticFrequency,williamson_original_delta V S nu mu hS hD,
    williamson_original_determinant V S nu mu hS hD,positive_pair_discriminant,Real.sqrt_sq_eq_abs]
  by_cases hle : nu ≤ mu
  · have hs : nu^2 ≤ mu^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hle) (add_nonneg hn.le hm.le)]
    rw [abs_of_nonpos (sub_nonpos.mpr hs)]
    have he : (nu^2+mu^2 - -(nu^2-mu^2))/2=nu^2 := by ring
    rw [he,Real.sqrt_sq_eq_abs,abs_of_pos hn,min_eq_left hle]
  · have hle' : mu ≤ nu := le_of_not_ge hle
    have hs : mu^2 ≤ nu^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hle') (add_nonneg hn.le hm.le)]
    rw [abs_of_nonneg (sub_nonneg.mpr hs)]
    have he : (nu^2+mu^2 - (nu^2-mu^2))/2=mu^2 := by ring
    rw [he,Real.sqrt_sq_eq_abs,abs_of_pos hm,min_eq_right hle']

 theorem williamson_largest_frequency (V S : Phase) (nu mu : ℝ)
    (hn : 0 < nu) (hm : 0 < mu) (hS : S*omega4*S.transpose=omega4)
    (hD : S*pairedDiagonal nu mu*S.transpose=V) :
    largestSymplecticFrequency V=max nu mu := by
  rw [largestSymplecticFrequency,williamson_original_delta V S nu mu hS hD,
    williamson_original_determinant V S nu mu hS hD,positive_pair_discriminant,Real.sqrt_sq_eq_abs]
  by_cases hle : nu ≤ mu
  · have hs : nu^2 ≤ mu^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hle) (add_nonneg hn.le hm.le)]
    rw [abs_of_nonpos (sub_nonpos.mpr hs)]
    have he : (nu^2+mu^2 + -(nu^2-mu^2))/2=mu^2 := by ring
    rw [he,Real.sqrt_sq_eq_abs,abs_of_pos hm,max_eq_right hle]
  · have hle' : mu ≤ nu := le_of_not_ge hle
    have hs : mu^2 ≤ nu^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hle') (add_nonneg hn.le hm.le)]
    rw [abs_of_nonneg (sub_nonneg.mpr hs)]
    have he : (nu^2+mu^2 + (nu^2-mu^2))/2=nu^2 := by ring
    rw [he,Real.sqrt_sq_eq_abs,abs_of_pos hn,max_eq_left hle']

 theorem original_positive_symplectic_frequencies (V : Phase) (hV : V.PosDef) :
    0 < smallestSymplecticFrequency V ∧
      smallestSymplecticFrequency V ≤ largestSymplecticFrequency V ∧
      0 ≤ (symplecticDelta V)^2-4*Matrix.det V := by
  obtain ⟨nu,mu,S,hn,hm,hS,hD⟩ := original_two_mode_williamson V hV
  rw [williamson_smallest_frequency V S nu mu hn hm hS hD,
    williamson_largest_frequency V S nu mu hn hm hS hD,
    williamson_original_delta V S nu mu hS hD,williamson_original_determinant V S nu mu hS hD,
    positive_pair_discriminant]
  exact ⟨lt_min hn hm,min_le_max, sq_nonneg _⟩

 theorem original_symplectic_squared_roots (V S : Phase) (nu mu : ℝ)
    (hS : S*omega4*S.transpose=omega4) (hD : S*pairedDiagonal nu mu*S.transpose=V) :
    (nu^2)^2-symplecticDelta V*nu^2+Matrix.det V=0 ∧
      (mu^2)^2-symplecticDelta V*mu^2+Matrix.det V=0 := by
  rw [williamson_original_delta V S nu mu hS hD,williamson_original_determinant V S nu mu hS hD]
  constructor <;> ring

end Mukanov.Sp4

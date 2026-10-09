import Inflation.Gaussian.PositiveCanonicalization
import Inflation.Bosonic.ThermalMeasurePrepare

/-! Real canonicalization with orientation confined to the classical outcome
matrix. Both Hilbert-unitary conjugations have determinant one. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic

def responseReflection : Mat2 := Matrix.diagonal (fun i : Fin 2 => if i=0 then 1 else -1)

@[simp] lemma response_reflection_det : Matrix.det responseReflection = -1 := by
  norm_num [responseReflection,Matrix.det_fin_two]

@[simp] lemma response_reflection_transpose : Matrix.transpose responseReflection=responseReflection := by
  simp [responseReflection,Mat2.transpose]

@[simp] lemma response_reflection_square : responseReflection*responseReflection=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [responseReflection,Matrix.mul_apply,Fin.sum_univ_two]

lemma reflected_response_det (X : Mat2) : Matrix.det (X*responseReflection) = -Matrix.det X := by
  rw [Matrix.det_mul,response_reflection_det,mul_neg_one]

def negativeResponseRight (X Y : Mat2) : Mat2 :=
  responseReflection * positiveResponseRight (X*responseReflection) Y * responseReflection

lemma negative_response_right_det (X Y : Mat2) (hY : Y.PosSemidef)
    (hd : 0 < Matrix.det Y) (ht : Matrix.det X < 0) :
    Matrix.det (negativeResponseRight X Y)=1 := by
  have hp : 0 < Matrix.det (X*responseReflection) := by rw [reflected_response_det]; linarith
  simp only [negativeResponseRight,Matrix.det_mul,response_reflection_det,
    positive_response_right_det _ Y hY hd hp]
  norm_num

lemma negative_response_reconstruction (X Y : Mat2) (hY : Y.PosSemidef)
    (hd : 0 < Matrix.det Y) (ht : Matrix.det X < 0) :
    positiveNoiseLeft Y * (Real.sqrt (-Matrix.det X) • responseReflection) *
      negativeResponseRight X Y = X := by
  have hp : 0 < Matrix.det (X*responseReflection) := by rw [reflected_response_det]; linarith
  have h := positive_response_reconstruction (X*responseReflection) Y hY hd hp
  rw [reflected_response_det] at h
  calc
    _ = (positiveNoiseLeft Y * (Real.sqrt (-Matrix.det X) • (1 : Mat2)) *
          positiveResponseRight (X*responseReflection) Y) * responseReflection := by
      simp only [negativeResponseRight,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,mul_assoc]
      rw [← mul_assoc responseReflection responseReflection,
        response_reflection_square,one_mul]
    _ = X := by rw [h,mul_assoc,response_reflection_square,mul_one]

def orientedCoreResponse (X : Mat2) : Mat2 :=
  if 0 < Matrix.det X then Real.sqrt (Matrix.det X) • (1 : Mat2)
  else Real.sqrt (-Matrix.det X) • responseReflection

def orientedInputResponse (X Y : Mat2) : Mat2 :=
  if 0 < Matrix.det X then positiveResponseRight X Y else negativeResponseRight X Y

lemma oriented_input_det (X Y : Mat2) (hY : Y.PosSemidef)
    (hd : 0 < Matrix.det Y) (ht : Matrix.det X ≠ 0) :
    Matrix.det (orientedInputResponse X Y)=1 := by
  unfold orientedInputResponse
  split_ifs with hp
  · exact positive_response_right_det X Y hY hd hp
  · exact negative_response_right_det X Y hY hd
      (lt_of_le_of_ne (not_lt.mp hp) ht)

lemma oriented_response_reconstruction (X Y : Mat2) (hY : Y.PosSemidef)
    (hd : 0 < Matrix.det Y) (ht : Matrix.det X ≠ 0) :
    positiveNoiseLeft Y * orientedCoreResponse X * orientedInputResponse X Y = X := by
  unfold orientedCoreResponse orientedInputResponse
  split_ifs with hp
  · exact positive_response_reconstruction X Y hY hd hp
  · exact negative_response_reconstruction X Y hY hd (lt_of_le_of_ne (not_lt.mp hp) ht)

lemma oriented_response_isotropic (X : Mat2) :
    orientedCoreResponse X * (orientedCoreResponse X).transpose =
      |Matrix.det X| • (1 : Mat2) := by
  simp only [Mat2.transpose]
  unfold orientedCoreResponse
  split_ifs with hp
  · rw [abs_of_pos hp]
    exact scalar_response_square _ hp.le
  · rw [abs_of_nonpos (not_lt.mp hp)]
    simp only [Matrix.transpose_smul,response_reflection_transpose,Matrix.smul_mul,
      Matrix.mul_smul,response_reflection_square,smul_smul]
    rw [← pow_two,Real.sq_sqrt (neg_nonneg.mpr (not_lt.mp hp))]

/-- The original EB threshold itself supplies strict positivity of the noise determinant. -/
lemma eb_threshold_noise_det_positive (X Y : Mat2)
    (hy : (1+|Matrix.det X|)/2 ≤ Real.sqrt (Matrix.det Y)) :
    0 < Matrix.det Y :=
  Real.sqrt_pos.mp (lt_of_lt_of_le (by linarith [abs_nonneg (Matrix.det X)]) hy)

end Inflation.Bosonic

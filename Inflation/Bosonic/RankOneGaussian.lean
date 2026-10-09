import Inflation.Bosonic.SharpGaussianPreparation
import Inflation.Bosonic.RankOneResponse

/-! Same-channel entanglement-breaking sufficiency for the nonzero rank-one
response. The sharp measurement, prepared density and output integral are
constructed from the original X,Y, including the pure-noise boundary. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open FockTraceClass

structure RankOneFactors (X : Mat2) where
  input : Fin 2 → ℝ
  output : Fin 2 → ℝ
  input_ne_zero : input ≠ 0
  output_ne_zero : output ≠ 0
  response : ∀ i j, X i j=output i*input j

def rankOneFactors (X : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0) : RankOneFactors X :=
  Classical.choice (by
    obtain ⟨u,v,hu,hv,h⟩ := rank_one_response_factors X hd hX
    exact ⟨⟨u,v,hu,hv,h⟩⟩)

lemma rank_one_factor_response (X : Mat2) (f : RankOneFactors X) :
    columnResponse f.output * quadratureInputMatrix f.input = X := by
  ext i j
  simp only [Matrix.mul_apply,columnResponse,Fin.sum_univ_two,ite_true,
    show (1:Fin 2) ≠ 0 by decide,ite_false,zero_mul,add_zero,quadrature_input_first_row]
  exact (f.response i j).symm

def rankOneInputChannel (X : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0) : FockChannel ℕ ℕ :=
  symplecticOneChannel (quadratureInputMatrix (rankOneFactors X hd hX).input)
    (quadrature_input_det _ (rankOneFactors X hd hX).input_ne_zero)

def rankOneCoreVector (X Y : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0) : Fin 2 → ℝ :=
  compensatedSharpVector Y (rankOneFactors X hd hX).output

def rankOneGaussianMeasurePrepare (X Y : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0)
    (hY : Y.PosSemidef) (hy : 1/2 ≤ Real.sqrt (Matrix.det Y)) : FockChannel ℕ ℕ :=
  (sharpGaussianPost Y hY hy).comp
    ((sharpGaussianCore (rankOneCoreVector X Y hd hX)).comp (rankOneInputChannel X hd hX))

/-- The exact response is the original singular matrix X, with no nonsingular replacement. -/
theorem rank_one_original_response (X Y : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0)
    (hY : Y.PosSemidef) (hy : 1/2 ≤ Real.sqrt (Matrix.det Y)) :
    sharpPreparationResponse Y * columnResponse (rankOneCoreVector X Y hd hX) *
      quadratureInputMatrix (rankOneFactors X hd hX).input = X := by
  rw [rankOneCoreVector,compensated_sharp_response Y hY hy]
  exact rank_one_factor_response X _

theorem rank_one_measure_prepare_weyl (X Y : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0)
    (hY : Y.PosSemidef) (hy : 1/2 ≤ Real.sqrt (Matrix.det Y)) :
    ActualGaussianWeylLaw (rankOneGaussianMeasurePrepare X Y hd hX hY hy) X Y := by
  let f := rankOneFactors X hd hX
  have hpre := implemented_unitary_gaussian_law
    (symplecticOneUnitary (quadratureInputMatrix f.input) (quadrature_input_det _ f.input_ne_zero))
    (quadratureInputMatrix f.input)
    (symplectic_one_implements _ (quadrature_input_det _ f.input_ne_zero))
  have hcore := sharp_gaussian_core_weyl (rankOneCoreVector X Y hd hX)
  have hpost := sharp_gaussian_post_weyl Y hY hy
  have h := actual_gaussian_weyl_comp _ _ _ _ _ _
    (actual_gaussian_weyl_comp _ _ _ _ _ _ hpre hcore) hpost
  have hx := rank_one_original_response X Y hd hX hY hy
  have hn := sharp_preparation_covariance Y hY hy
  simpa only [rankOneGaussianMeasurePrepare,rankOneInputChannel,symplecticOneChannel,
    Matrix.mul_zero,Matrix.zero_mul,add_zero,← mul_assoc,f,hx,hn] using h

/-- Full-reference EB is derived from the sharp output integral, then physical processing. -/
theorem rank_one_measure_prepare_eb (X Y : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0)
    (hY : Y.PosSemidef) (hy : 1/2 ≤ Real.sqrt (Matrix.det Y)) :
    (rankOneGaussianMeasurePrepare X Y hd hX hY hy).IsEntanglementBreaking :=
  FockChannel.eb_postprocessing _ _
    (FockChannel.eb_preprocessing _ _ (sharp_gaussian_core_eb _))

/-- Full complex-input characteristic uniqueness identifies every reference extension. -/
theorem actual_rank_one_gaussian_eq_measure_prepare (C : FockChannel ℕ ℕ) (X Y : Mat2)
    (hC : ActualGaussianWeylLaw C X Y) (hd : Matrix.det X=0) (hX : X ≠ 0)
    (hY : Y.PosSemidef) (hy : 1/2 ≤ Real.sqrt (Matrix.det Y)) :
    C=rankOneGaussianMeasurePrepare X Y hd hX hY hy :=
  actual_gaussian_weyl_unique _ _ _ _ hC (rank_one_measure_prepare_weyl X Y hd hX hY hy)

/-- The nonzero singular original channel is EB at every allowed noise level. -/
theorem actual_rank_one_gaussian_eb (C : FockChannel ℕ ℕ) (X Y : Mat2)
    (hC : ActualGaussianWeylLaw C X Y) (hd : Matrix.det X=0) (hX : X ≠ 0)
    (hY : Y.PosSemidef) (hy : 1/2 ≤ Real.sqrt (Matrix.det Y)) : C.IsEntanglementBreaking := by
  rw [actual_rank_one_gaussian_eq_measure_prepare C X Y hC hd hX hY hy]
  exact rank_one_measure_prepare_eb X Y hd hX hY hy

end Inflation.Bosonic

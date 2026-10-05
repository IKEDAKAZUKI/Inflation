import Mukanov.Bosonic.RankOnePVM
import Mukanov.Bosonic.DisplacementGenerator
import Mukanov.Bosonic.WeylQuadratureCore

/-! The sharp spectral measure uses the original quadrature generator.
The strong derivative graph is transported by the onto position transform,
and its action on the original exponential core is explicitly identified. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open MeasureTheory InnerProductSpace Filter Topology
open scoped ENNReal ComplexOrder

def positionMultiplierGroup (t : ℝ) : PositionL2 →L[ℂ] PositionL2 :=
  realMultiplier (positionPhase t) (position_phase_continuous t).aestronglyMeasurable
    1 (fun q => (position_phase_norm t q).le)

lemma position_weyl_parameter_scale (t : ℝ) :
    positionWeylParameter t=t • positionWeylParameter 1 := by
  ext i
  fin_cases i <;> simp [positionWeylParameter]

lemma position_multiplier_original_action (t : ℝ) (x : FockSpace ℕ) :
    positionMultiplierGroup t (positionAnalysis x)=
      positionAnalysis (displacement ((t:ℂ)*weylAmplitude (positionWeylParameter 1)) x) := by
  have h := congrArg (fun L : FockSpace ℕ →L[ℂ] PositionL2 => L x)
    (position_weyl_intertwining t)
  change positionAnalysis (weyl (positionWeylParameter t) x)=positionMultiplierGroup t (positionAnalysis x) at h
  rw [weyl,position_weyl_parameter_scale,weyl_amplitude_real_smul] at h
  exact h.symm

lemma position_adjoint_analysis_apply (x : FockSpace ℕ) :
    positionAnalysis.adjoint (positionAnalysis x)=x :=
  congrArg (fun L : FockOperator ℕ => L x) position_analysis_adjoint_identity

/-- Equality of the actual full strong-derivative graphs under the unitary
position transform. No finite-support restriction is imposed on x or y. -/
theorem position_strong_generator_graph (x y : FockSpace ℕ) :
    HasDisplacementGeneratorImage (weylAmplitude (positionWeylParameter 1)) x y ↔
      HasDerivAt (fun t : ℝ => positionMultiplierGroup t (positionAnalysis x))
        (positionAnalysis y) 0 := by
  constructor
  · intro h
    have hd := (positionAnalysis.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
    change HasDerivAt (fun t : ℝ => positionAnalysis
      (displacement ((t:ℂ)*weylAmplitude (positionWeylParameter 1)) x)) (positionAnalysis y) 0 at hd
    simpa only [position_multiplier_original_action] using hd
  · intro h
    have hd := (positionAnalysis.adjoint.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
    change HasDerivAt (fun t : ℝ => positionAnalysis.adjoint
      (positionMultiplierGroup t (positionAnalysis x))) (positionAnalysis.adjoint (positionAnalysis y)) 0 at hd
    simpa only [HasDisplacementGeneratorImage,position_multiplier_original_action,position_adjoint_analysis_apply] using hd

/-- Onto realization identifies the derivative domain itself, as well as its graph. -/
theorem position_strong_generator_domain (x : FockSpace ℕ) :
    x ∈ displacementGeneratorDomain (weylAmplitude (positionWeylParameter 1)) ↔
      ∃ g : PositionL2, HasDerivAt (fun t : ℝ => positionMultiplierGroup t (positionAnalysis x)) g 0 := by
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨positionAnalysis y,(position_strong_generator_graph x y).mp hy⟩
  · rintro ⟨g,hg⟩
    obtain ⟨y,rfl⟩ := position_analysis_surjective g
    exact ⟨y,(position_strong_generator_graph x y).mpr hg⟩

lemma one_pullback_real_smul (X : Mat2) (t : ℝ) (xi : WeylSpace) :
    oneWeylPullback X (t • xi)=t • oneWeylPullback X xi := by
  ext j
  simp only [oneWeylPullback,WithLp.ofLp_toLp,PiLp.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- The Fourier operators of the rank-one joint PVM differentiate to the
original number-basis quadrature graph on the original exponential core. -/
theorem rank_one_pvm_original_quadrature_core (X : Mat2) (hd : Matrix.det X=0) (hX : X ≠ 0)
    (xi : WeylSpace) (z w : ℂ) :
    ∃ R : Fin 2 × Fin 2 → FockSpace (ℕ × ℕ),
      (∀ i, HasQuadratureImage i (exponentialProduct z w) (R i)) ∧
      HasDerivAt (fun t : ℝ => fockAmplifyOperator
        (rankOneMeasurementFourier X hd hX (t • xi)) (exponentialProduct z w))
        (Complex.I • (((oneWeylPullback X xi) 0:ℂ) • R (0,0) +
          ((oneWeylPullback X xi) 1:ℂ) • R (0,1))) 0 := by
  obtain ⟨R,hR,hder⟩ := original_quadrature_weyl_core (oneWeylPullback X xi) z w
  refine ⟨R,hR,?_⟩
  simpa only [rank_one_pvm_fourier,one_pullback_real_smul] using hder

end Mukanov.Bosonic

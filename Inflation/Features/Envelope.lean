import Mathlib

/-! Exact row-envelope algebra for Cosmology.pdf, equations (68)-(70).
Rows use the Euclidean sum of squares explicitly. Equation (69)'s numerical
coefficient is recorded separately from the exact harmonic identity. -/
noncomputable section
set_option autoImplicit false
namespace Inflation.Features

abbrev Row := Fin 2 → ℝ

def rowDot (u v : Row) : ℝ := u 0*v 0+u 1*v 1
def rowSq (u : Row) : ℝ := rowDot u u
def rowArea (u v : Row) : ℝ := u 0*v 1-u 1*v 0
def rowTotal (u v : Row) : ℝ := rowSq u+rowSq v

def mixedS (u v : Row) (theta : ℝ) : Row :=
  fun i => u i*Real.cos theta+v i*Real.sin theta

def mixedE (u v : Row) (theta : ℝ) : Row :=
  fun i => -u i*Real.sin theta+v i*Real.cos theta

def envelope (u v : Row) (theta : ℝ) : ℝ :=
  rowSq (mixedS u v theta)/rowTotal u v

def amplitudeRadicand (u v : Row) : ℝ :=
  (rowSq u-rowSq v)^2/4+(rowDot u v)^2

def envelopeAmplitude (u v : Row) : ℝ :=
  Real.sqrt (amplitudeRadicand u v)/rowTotal u v

theorem rowSq_nonneg (u : Row) : 0≤rowSq u := by
  dsimp [rowSq,rowDot]
  nlinarith [sq_nonneg (u 0),sq_nonneg (u 1)]

theorem rowSq_eq_sum (u : Row) : rowSq u=∑ i : Fin 2,(u i)^2 := by
  simp [rowSq,rowDot,Fin.sum_univ_two,pow_two]

theorem row_gram_identity (u v : Row) :
    rowSq u*rowSq v-(rowDot u v)^2=(rowArea u v)^2 := by
  dsimp [rowSq,rowDot,rowArea]
  ring

theorem mixed_total (u v : Row) (theta : ℝ) :
    rowSq (mixedS u v theta)+rowSq (mixedE u v theta)=rowTotal u v := by
  have h := Real.sin_sq_add_cos_sq theta
  calc
    _ = rowTotal u v*((Real.sin theta)^2+(Real.cos theta)^2) := by
      dsimp [rowSq,rowDot,rowTotal,mixedS,mixedE]
      ring
    _ = _ := by rw [h]; ring

theorem mixed_area (u v : Row) (theta : ℝ) :
    rowArea (mixedS u v theta) (mixedE u v theta)=rowArea u v := by
  calc
    _ = rowArea u v*((Real.sin theta)^2+(Real.cos theta)^2) := by
      dsimp [rowArea,mixedS,mixedE]
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq]; ring

/-- Equation (68) for the exact limiting row rotation. -/
theorem equation68 (u v : Row) (theta : ℝ) :
    rowSq (mixedS u v theta)=rowTotal u v/2+
      (rowSq u-rowSq v)/2*Real.cos (2*theta)+rowDot u v*Real.sin (2*theta) := by
  rw [Real.cos_two_mul,Real.sin_two_mul]
  have h := Real.sin_sq_add_cos_sq theta
  have hu := congrArg (fun z : ℝ => rowSq u*z) h
  have hv := congrArg (fun z : ℝ => rowSq v*z) h
  calc
    _ = rowSq u*(Real.cos theta)^2+rowSq v*(Real.sin theta)^2+
      2*rowDot u v*Real.sin theta*Real.cos theta := by
      dsimp [rowSq,rowDot,mixedS]
      ring
    _ = _ := by dsimp [rowTotal]; nlinarith [hu,hv]

/-- The exact harmonic form underlying (69), with its model-dependent coefficients. -/
theorem envelope_harmonic (u v : Row) (hD : 0<rowTotal u v) (theta : ℝ) :
    envelope u v theta=1/2+
      (rowSq u-rowSq v)/(2*rowTotal u v)*Real.cos (2*theta)+
      rowDot u v/rowTotal u v*Real.sin (2*theta) := by
  unfold envelope
  rw [equation68]
  field_simp [hD.ne']
  <;> ring

theorem envelope_eq_fraction (u v : Row) (theta : ℝ) :
    envelope u v theta=rowSq (mixedS u v theta)/
      (rowSq (mixedS u v theta)+rowSq (mixedE u v theta)) := by
  rw [mixed_total]
  rfl

theorem envelope_range (u v : Row) (hD : 0<rowTotal u v) (theta : ℝ) :
    0≤envelope u v theta ∧ envelope u v theta≤1 := by
  have hs := rowSq_nonneg (mixedS u v theta)
  have he := rowSq_nonneg (mixedE u v theta)
  have ht := mixed_total u v theta
  exact ⟨div_nonneg hs hD.le,(div_le_one hD).mpr (by linarith)⟩

theorem amplitude_radicand_nonneg (u v : Row) : 0≤amplitudeRadicand u v := by
  unfold amplitudeRadicand
  positivity

theorem amplitude_gram (u v : Row) :
    4*amplitudeRadicand u v=(rowTotal u v)^2-4*(rowArea u v)^2 := by
  have hg := row_gram_identity u v
  dsimp [amplitudeRadicand,rowTotal]
  nlinarith

/-- Equation (70) is invariant under the mixing phase. -/
theorem equation70 (u v : Row) (theta : ℝ) :
    envelopeAmplitude (mixedS u v theta) (mixedE u v theta)=envelopeAmplitude u v := by
  have ht : rowTotal (mixedS u v theta) (mixedE u v theta)=rowTotal u v := mixed_total u v theta
  have ha : amplitudeRadicand (mixedS u v theta) (mixedE u v theta)=amplitudeRadicand u v := by
    have h1 := amplitude_gram (mixedS u v theta) (mixedE u v theta)
    rw [ht,mixed_area] at h1
    nlinarith [amplitude_gram u v]
  simp only [envelopeAmplitude,ht,ha]

theorem amplitude_bounds (u v : Row) (hD : 0<rowTotal u v) :
    0≤envelopeAmplitude u v ∧ envelopeAmplitude u v≤1/2 := by
  have hs := Real.sqrt_nonneg (amplitudeRadicand u v)
  have hsq := Real.sq_sqrt (amplitude_radicand_nonneg u v)
  have hg := amplitude_gram u v
  constructor
  · exact div_nonneg hs hD.le
  · unfold envelopeAmplitude
    apply (div_le_iff₀ hD).mpr
    nlinarith [sq_nonneg (rowArea u v)]

theorem relative_amplitude_gram (u v : Row) (hD : 0<rowTotal u v) :
    (2*envelopeAmplitude u v)^2=1-4*(rowArea u v)^2/(rowTotal u v)^2 := by
  unfold envelopeAmplitude
  have hs := Real.sq_sqrt (amplitude_radicand_nonneg u v)
  have hg := amplitude_gram u v
  field_simp [hD.ne']
  nlinarith

theorem envelope_pi_periodic (u v : Row) : Function.Periodic (envelope u v) Real.pi := by
  intro theta
  dsimp [envelope,rowSq,rowDot,mixedS]
  rw [Real.cos_add_pi,Real.sin_add_pi]
  ring

/-- A maximally modulated algebraic example fixes the amplitude independently of r. -/
theorem pure_beam_splitter_amplitude :
    envelopeAmplitude ![1,0] ![0,0]=1/2 := by
  norm_num [envelopeAmplitude,amplitudeRadicand,rowTotal,rowSq,rowDot]

end Inflation.Features

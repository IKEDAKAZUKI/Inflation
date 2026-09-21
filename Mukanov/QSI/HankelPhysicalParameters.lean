import Mukanov.QSI.HankelContinuity

namespace Mukanov
open Filter Topology Set

/-- An open chart in the original physical (mu,sigma_c) plane. -/
def QSIHankelPhysicalChart : Set (ℝ×ℝ) := Ioo 0 (1/2) ×ˢ Ioo 0 1

lemma qsiHankelPhysicalChart_isOpen : IsOpen QSIHankelPhysicalChart := isOpen_Ioo.prod isOpen_Ioo

lemma qsiHankelOrder_local_bounds {mu : ℝ} (hm : 0 < mu) (hl : mu < 1/2) :
    1 < qsiHankelOrder mu ∧ qsiHankelOrder mu < 3/2 := by
  have hsq : 0 < mu^2 := sq_pos_of_pos hm
  have hrad : 0 ≤ 9/4-mu^2 := by nlinarith
  have hs := Real.sq_sqrt hrad
  have hp := Real.sqrt_nonneg (9/4-mu^2)
  unfold qsiHankelOrder
  constructor <;> nlinarith

lemma qsiHankel_local_sin_ne_zero {mu : ℝ} (hm : 0 < mu) (hl : mu < 1/2) :
    Real.sin (Real.pi*qsiHankelOrder mu) ≠ 0 := by
  have hb := qsiHankelOrder_local_bounds hm hl
  have hp : 0 < Real.pi*(qsiHankelOrder mu-1) := mul_pos Real.pi_pos (by linarith)
  have hlt : Real.pi*(qsiHankelOrder mu-1) < Real.pi := by
    have h := mul_lt_mul_of_pos_left (show qsiHankelOrder mu-1 < 1 by linarith) Real.pi_pos
    simpa using h
  have hs := Real.sin_pos_of_pos_of_lt_pi hp hlt
  have he : Real.pi*qsiHankelOrder mu=Real.pi*(qsiHankelOrder mu-1)+Real.pi := by ring
  rw [he,Real.sin_add_pi]
  exact neg_ne_zero.mpr hs.ne'

lemma qsiHankelOrder_continuous : Continuous qsiHankelOrder := by unfold qsiHankelOrder; fun_prop

theorem qsiHankelSQ_physical_continuousAt {p : ℝ×ℝ} (hp : p ∈ QSIHankelPhysicalChart) :
    ContinuousAt (fun x : ℝ×ℝ => qsiHankelS (qsiHankelOrder x.1) x.2) p ∧
    ContinuousAt (fun x : ℝ×ℝ => qsiHankelQ (qsiHankelOrder x.1) x.2) p := by
  have hnu := qsiHankelOrder_local_bounds hp.1.1 hp.1.2
  have hs := qsiHankel_local_sin_ne_zero hp.1.1 hp.1.2
  have h := qsiHankelSQ_joint_continuousAt (by linarith : 0 < qsiHankelOrder p.1)
    hnu.2 hp.2.1 hp.2.2 hs
  have hc : ContinuousAt (fun x : ℝ×ℝ => (qsiHankelOrder x.1,x.2)) p :=
    (qsiHankelOrder_continuous.comp continuous_fst).continuousAt.prodMk continuous_snd.continuousAt
  exact ⟨h.1.comp (f := fun x : ℝ×ℝ => (qsiHankelOrder x.1,x.2))
    (g := fun y : ℝ×ℝ => qsiHankelS y.1 y.2) hc,
    h.2.comp (f := fun x : ℝ×ℝ => (qsiHankelOrder x.1,x.2))
    (g := fun y : ℝ×ℝ => qsiHankelQ y.1 y.2) hc⟩

/-- Strict positivity follows from the canonical signed Wronskian. -/
theorem qsiHankelS_pos {nu z : ℝ} (hz : 0 < z) (hs : Real.sin (Real.pi*nu) ≠ 0) :
    0 < qsiHankelS nu z := by
  have hw := qsiHankel_signed_normalization hz hs
  rw [← qsiHankelPhi_normSq]
  have hn := Complex.normSq_nonneg (qsiHankelPhi nu z)
  by_contra h
  have he : Complex.normSq (qsiHankelPhi nu z)=0 := le_antisymm (le_of_not_gt h) hn
  have hp : qsiHankelPhi nu z=0 := Complex.normSq_eq_zero.mp he
  norm_num [hp] at hw

/-- This is the original momentum amplitude, not a normalized surrogate. -/
theorem qsiHankelMomentum_normSq {nu z : ℝ} (hz : 0 < z)
    (hs : Real.sin (Real.pi*nu) ≠ 0) :
    Complex.normSq (qsiHankelMomentum nu z)=(qsiHankelQ nu z^2+1/4)/qsiHankelS nu z := by
  have hw := qsiHankel_signed_normalization hz hs
  have hp := qsiHankelS_pos hz hs
  have h := Complex.normSq_mul (star (qsiHankelPhi nu z)) (qsiHankelMomentum nu z)
  have he : Complex.normSq (star (qsiHankelPhi nu z))=qsiHankelS nu z := by
    simpa using qsiHankelPhi_normSq nu z
  rw [he] at h
  rw [Complex.normSq_apply,qsiHankel_product_re,hw] at h
  apply (eq_div_iff hp.ne').mpr
  nlinarith only [h]

noncomputable def qsiHankelChartA (p : ℝ×ℝ) : ℝ := 3*qsiHankelS (qsiHankelOrder p.1) p.2
noncomputable def qsiHankelChartB (p : ℝ×ℝ) : ℝ := 3*qsiHankelQ (qsiHankelOrder p.1) p.2
noncomputable def qsiHankelChartC (p : ℝ×ℝ) : ℝ :=
  3*(qsiHankelQ (qsiHankelOrder p.1) p.2^2+1/4)/qsiHankelS (qsiHankelOrder p.1) p.2

/-- The chart equals the three original canonical moments everywhere here. -/
theorem qsiHankelChart_original_entries {p : ℝ×ℝ} (hp : p ∈ QSIHankelPhysicalChart) :
    qsiHankelChartA p=3*Complex.normSq (qsiHankelPhi (qsiHankelOrder p.1) p.2) ∧
    qsiHankelChartB p=3*(star (qsiHankelPhi (qsiHankelOrder p.1) p.2)*
      qsiHankelMomentum (qsiHankelOrder p.1) p.2).re ∧
    qsiHankelChartC p=3*Complex.normSq (qsiHankelMomentum (qsiHankelOrder p.1) p.2) := by
  have hs := qsiHankel_local_sin_ne_zero hp.1.1 hp.1.2
  simp only [qsiHankelChartA,qsiHankelChartB,qsiHankelChartC,qsiHankelPhi_normSq,
    qsiHankel_product_re,qsiHankelMomentum_normSq hp.2.1 hs,mul_div_assoc,and_self]

theorem qsiHankelChart_entries_continuousAt {p : ℝ×ℝ} (hp : p ∈ QSIHankelPhysicalChart) :
    ContinuousAt qsiHankelChartA p ∧ ContinuousAt qsiHankelChartB p ∧ ContinuousAt qsiHankelChartC p := by
  have hS := (qsiHankelSQ_physical_continuousAt hp).1
  have hQ := (qsiHankelSQ_physical_continuousAt hp).2
  have hs := qsiHankelS_pos hp.2.1 (qsiHankel_local_sin_ne_zero hp.1.1 hp.1.2)
  unfold qsiHankelChartA qsiHankelChartB qsiHankelChartC
  refine ⟨?_,?_,?_⟩ <;> fun_prop (disch := positivity)

end Mukanov

import Mukanov.Persistent.LatestPDFTheorem2

/-! Qualitative consequences of the exact PDF bounds. Periodicity refers
to invariant differences over one logarithmic preparation period. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

theorem scalar_limit_zero_of_tail_bound {f e : ℝ → ℝ} {C b : ℝ}
    (he : Tendsto e atTop (𝓝 (0:ℝ)))
    (hb : ∀ t≥b,|f t|≤C*e t) : Tendsto f atTop (𝓝 (0:ℝ)) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hr : Tendsto (fun t => C*e t) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul he
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hr
  filter_upwards [eventually_ge_atTop b] with t ht
  simpa only [Real.norm_eq_abs] using hb t ht

/-- The three invariant differences converge to zero. This predicate does not
assert convergence of the response itself or periodicity of raw matrix entries. -/
def LatestPDFInvariantPeriodicity (d : LatestPDFUVData) (W : ℝ → Mat4) (VE : Mat2) (x : ℝ) : Prop :=
  Tendsto (fun t => flowResponse W x (periodShift d.rInf t)-flowResponse W x t) atTop (𝓝 (0:ℝ)) ∧
  Tendsto (fun t => Matrix.det (flowNoise W VE x (periodShift d.rInf t))-Matrix.det (flowNoise W VE x t)) atTop (𝓝 (0:ℝ)) ∧
  Tendsto (fun t => Real.sqrt (Matrix.det (flowNoise W VE x (periodShift d.rInf t)))-
    Real.sqrt (Matrix.det (flowNoise W VE x t))) atTop (𝓝 (0:ℝ))

theorem latestPDF_periodicity_of_quantitative {d : LatestPDFUVData} {a : ℝ}
    {W : ℝ → Mat4} {M : ℝ → PositiveModes}
    (h : LatestPDFTheorem2Conclusion d a W M)
    (he : Tendsto d.epsUV atTop (𝓝 (0:ℝ))) (VE : Mat2) (hVE : VE.PosSemidef) {x : ℝ} (hx : 0<x) :
    LatestPDFInvariantPeriodicity d W VE x := by
  obtain ⟨C,Cy,Cs,b,hC,hCy,hCs,hb,hxb,hbounds⟩ := h.quantitative VE hVE
    (fun _ => (1/2:ℝ) • (1:Mat4)) (fun _ => 0)
    (fun _ _ => by simp) tendsto_const_nhds x hx
  refine ⟨scalar_limit_zero_of_tail_bound (C := C) (b := b) he (fun t ht => ?_),
    scalar_limit_zero_of_tail_bound (C := C) (b := b) he (fun t ht => ?_),
    scalar_limit_zero_of_tail_bound (C := Cy) (b := b) he (fun t ht => ?_)⟩
  · exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hbounds t ht).1
  · exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hbounds t ht).1
  · exact (le_add_of_nonneg_left (abs_nonneg _)).trans (hbounds t ht).2.1

/-- The latest PDF theorem and qualitative periodicity share exactly the same
W, same independently normalized BD modes, and same fixed environment. -/
theorem latestPDF_theorem2_with_periodicity (d : LatestPDFUVData) {a cK : ℝ}
    (h : LatestPDFUVHypotheses d a cK) :
    ∃ W : ℝ → Mat4,∃ M : ℝ → PositiveModes,
      LatestPDFTheorem2Conclusion d a W M ∧
      ∀ VE : Mat2,VE.PosSemidef → ∀ x>0,LatestPDFInvariantPeriodicity d W VE x := by
  obtain ⟨W,M,hM⟩ := latestPDF_theorem2 d h
  exact ⟨W,M,hM,fun VE hVE x hx => latestPDF_periodicity_of_quantitative hM h.epsUV_tends VE hVE hx⟩

/-- Recover the given raw generator from the source interaction-picture
identity, equation 43. No independent raw coefficient is silently substituted. -/
theorem latestPDF_raw_generator_identification (d : LatestPDFUVData) (G : ℝ → Mat4)
    (hG : ∀ x>0,d.Gtilde x=(d.toUV.freeFrame x)⁻¹*(G x+omega4)*d.toUV.freeFrame x) :
    ∀ x>0,G x=d.toUV.rawGenerator x := by
  intro x hx
  have hSym := freeRotation4_symplectic (x-d.xStar)
  have hInv : d.toUV.freeFrame x*(d.toUV.freeFrame x)⁻¹=1 := paperSymplectic_mul_inv hSym
  have hOrth : (d.toUV.freeFrame x).transpose*d.toUV.freeFrame x=1 := freeRotation4_orthogonal (x-d.xStar)
  have hOrth' : d.toUV.freeFrame x*(d.toUV.freeFrame x).transpose=1 := mul_eq_one_comm.mp hOrth
  unfold UVKernelData.rawGenerator
  change G x= -omega4+d.toUV.freeFrame x*d.Gtilde x*(d.toUV.freeFrame x).transpose
  rw [hG x hx]
  calc
    _ = -omega4+(G x+omega4) := by abel
    _ = -omega4+(d.toUV.freeFrame x*(d.toUV.freeFrame x)⁻¹)*(G x+omega4)*
      (d.toUV.freeFrame x*(d.toUV.freeFrame x).transpose) := by rw [hInv,hOrth']; simp
    _ = _ := by noncomm_ring

end Mukanov

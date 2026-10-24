import Inflation.Modulation.RowInvariant
import Mathlib.Topology.Order.Compact

/-! Uniform norm comparison for positive homogeneous quadratics on the
actual finite-dimensional real row space. Constants are constructed by
compactness, before they are used in the dynamics. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Set Metric Topology

def QuadraticScaling (f : Row4 → ℝ) : Prop :=
  ∀ c : ℝ,∀ y : Row4,f (c • y)=c^2*f y

theorem quadratic_zero {f : Row4 → ℝ} (h : QuadraticScaling f) : f 0=0 := by
  simpa using h 0 0

theorem quadratic_norm_comparison (f : Row4 → ℝ)
    (hc : Continuous f) (hscale : QuadraticScaling f)
    (hpos : ∀ y : Row4,y ≠ 0 → 0<f y) :
    ∃ a b : ℝ,0<a ∧ 0<b ∧ ∀ y : Row4,a*‖y‖^2≤f y ∧ f y≤b*‖y‖^2 := by
  have hn : (sphere (0:Row4) 1).Nonempty := by
    refine ⟨(1:Row4),?_⟩
    simp [mem_sphere,dist_eq_norm]
  obtain ⟨v,hv,hmin⟩ := (isCompact_sphere (0:Row4) 1).exists_isMinOn hn hc.continuousOn
  obtain ⟨w,hw,hmax⟩ := (isCompact_sphere (0:Row4) 1).exists_isMaxOn hn hc.continuousOn
  have hvn : ‖v‖=1 := by simpa [mem_sphere,dist_eq_norm] using hv
  have hwn : ‖w‖=1 := by simpa [mem_sphere,dist_eq_norm] using hw
  have hpv : 0<f v := hpos v (by intro he; simp [he] at hvn)
  have hpw : 0<f w := hpos w (by intro he; simp [he] at hwn)
  refine ⟨f v,f w,hpv,hpw,?_⟩
  intro y
  by_cases hy : y=0
  · simp [hy,quadratic_zero hscale]
  have hy0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hunit : ‖‖y‖⁻¹ • y‖=1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ hy0]
  have hmem : ‖y‖⁻¹ • y ∈ sphere (0:Row4) 1 := by simpa [mem_sphere,dist_eq_norm] using hunit
  have hl := hmin hmem
  have hu := hmax hmem
  change f v≤f (‖y‖⁻¹ • y) at hl
  change f (‖y‖⁻¹ • y)≤f w at hu
  rw [hscale] at hl hu
  constructor
  · have he := mul_le_mul_of_nonneg_right hl (sq_nonneg ‖y‖)
    convert! he using 1
    field_simp
  · have he := mul_le_mul_of_nonneg_right hu (sq_nonneg ‖y‖)
    convert! he using 1
    field_simp

/-- Any continuous quadratic is bounded by the positive energy quadratic. -/
theorem quadratic_energy_domination (f g : Row4 → ℝ)
    (hf : Continuous f) (hfscale : QuadraticScaling f)
    (hfpos : ∀ y : Row4,y ≠ 0 → 0<f y)
    (hg : Continuous g) (hgscale : QuadraticScaling g) :
    ∃ C : ℝ,0<C ∧ ∀ y : Row4,|g y|≤C*f y := by
  obtain ⟨a,b,ha,hb,hfbound⟩ := quadratic_norm_comparison f hf hfscale hfpos
  have hpos (y : Row4) (hy : y ≠ 0) : 0 < |g y|+f y :=
    add_pos_of_nonneg_of_pos (abs_nonneg _) (hfpos y hy)
  have hscale : QuadraticScaling (fun y => |g y|+f y) := by
    intro c y
    change |g (c • y)|+f (c • y)=c^2*(|g y|+f y)
    rw [hgscale,hfscale,abs_mul,abs_of_nonneg (sq_nonneg c)]
    ring
  obtain ⟨a2,b2,ha2,hb2,hgbound⟩ := quadratic_norm_comparison (fun y => |g y|+f y)
    (hg.abs.add hf) hscale hpos
  refine ⟨b2/a,div_pos hb2 ha,?_⟩
  intro y
  have hfnon : 0≤f y := by
    by_cases hy : y=0
    · simp [hy,quadratic_zero hfscale]
    · exact (hfpos y hy).le
  have hgupper : |g y|≤b2*‖y‖^2 := by linarith [(hgbound y).2]
  have henergy := mul_le_mul_of_nonneg_left (hfbound y).1 (div_nonneg hb2.le ha.le)
  have he : (b2/a)*(a*‖y‖^2)=b2*‖y‖^2 := by field_simp
  rw [he] at henergy
  exact hgupper.trans henergy

end Inflation.Modulation

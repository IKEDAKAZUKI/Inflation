import Inflation.Ultraviolet.NormalizedUniqueness

/-! Oscillatory and absolutely integrable tails of the ultraviolet generator.
The oscillatory primitive is a limit of finite interval integrals. Its
boundedness is proved from local integrability and improper convergence. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator

theorem improper_primitive_base_formula {f : ℝ → Mat4} {a x : ℝ}
    (hf : LocallyIntervalIntegrableOnIci f a)
    (hp : ∀ z≥a,ImproperIntegrableAtTop f z) (hx : a≤x) :
    improperIntegralAtTop f x=improperIntegralAtTop f a-∫ u in a..x,f u := by
  have h := improperIntegralAtTop_sub_on_Ici hf le_rfl hx (hp a le_rfl) (hp x hx)
  calc
    _ = (improperIntegralAtTop f x-improperIntegralAtTop f a)+improperIntegralAtTop f a := by abel
    _ = _ := by rw [h]; abel

theorem improper_primitive_tends_zero {f : ℝ → Mat4} {a : ℝ}
    (hf : LocallyIntervalIntegrableOnIci f a)
    (hp : ∀ z≥a,ImproperIntegrableAtTop f z) :
    Tendsto (improperIntegralAtTop f) atTop (𝓝 (0:Mat4)) := by
  have ht := (tendsto_const_nhds : Tendsto (fun _ : ℝ => improperIntegralAtTop f a)
    atTop (𝓝 (improperIntegralAtTop f a))).sub
      (hasImproperIntegralAtTop_improperIntegralAtTop (hp a le_rfl))
  simp only [sub_self] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop a] with x hx
  exact (improper_primitive_base_formula hf hp hx).symm

theorem improper_primitive_compact_AC {f : ℝ → Mat4} {a b : ℝ}
    (hf : LocallyIntervalIntegrableOnIci f a)
    (hp : ∀ z≥a,ImproperIntegrableAtTop f z) (hb : a≤b) :
    AbsolutelyContinuousOnInterval (improperIntegralAtTop f) a b := by
  apply ac_congr_on ((ac_constant (improperIntegralAtTop f a) a b).fun_sub
    (matrixIntervalPrimitive_ac (hf a le_rfl b hb)))
  intro x hx
  rw [uIcc_of_le hb] at hx
  exact (improper_primitive_base_formula hf hp hx.1).symm

/-- The finite part is bounded by continuity and compactness, the remaining
half-line by the actual vanishing improper tail. Boundedness follows on the complete half-line. -/
theorem improper_primitive_norm_bddAbove {f : ℝ → Mat4} {a t : ℝ}
    (hf : LocallyIntervalIntegrableOnIci f a)
    (hp : ∀ z≥a,ImproperIntegrableAtTop f z) (ht : a≤t) :
    BddAbove ((fun z => ‖improperIntegralAtTop f z‖) '' Ici t) := by
  have hn : Tendsto (fun z => ‖improperIntegralAtTop f z‖) atTop (𝓝 (0:ℝ)) := by
    simpa only [norm_zero] using (improper_primitive_tends_zero hf hp).norm
  obtain ⟨b,hb⟩ := eventually_atTop.mp (hn.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  let c := max b t
  have htc : t≤c := le_max_right _ _
  have hac : a≤c := ht.trans htc
  have hc := (improper_primitive_compact_AC hf hp hac).continuousOn.norm
  rw [uIcc_of_le hac] at hc
  obtain ⟨M,hM⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  refine ⟨max M 1,?_⟩
  rintro y ⟨z,hz,rfl⟩
  by_cases hzc : z≤c
  · exact (hM ⟨z,⟨ht.trans hz,hzc⟩,rfl⟩).trans (le_max_left _ _)
  · exact (hb z ((le_max_left b t).trans (le_of_not_ge hzc))).le.trans (le_max_right _ _)

/-- The supremum norm of the oscillatory primitive on the remaining half-line. -/
def exactOscillatoryTail (f : ℝ → Mat4) (t : ℝ) : ℝ :=
  sSup ((fun z => ‖improperIntegralAtTop f z‖) '' Ici t)

theorem exactOscillatoryTail_nonempty (f : ℝ → Mat4) (t : ℝ) :
    ((fun z => ‖improperIntegralAtTop f z‖) '' Ici t).Nonempty :=
  ⟨‖improperIntegralAtTop f t‖,t,(by change t≤t; exact le_refl t),rfl⟩

theorem exactOscillatoryTail_bound {f : ℝ → Mat4} {a t : ℝ}
    (hf : LocallyIntervalIntegrableOnIci f a)
    (hp : ∀ z≥a,ImproperIntegrableAtTop f z) (ht : a≤t) :
    ‖improperIntegralAtTop f t‖≤exactOscillatoryTail f t :=
  le_csSup (improper_primitive_norm_bddAbove hf hp ht) ⟨t,(by change t≤t; exact le_refl t),rfl⟩

theorem exactOscillatoryTail_nonneg {f : ℝ → Mat4} {a t : ℝ}
    (hf : LocallyIntervalIntegrableOnIci f a)
    (hp : ∀ z≥a,ImproperIntegrableAtTop f z) (ht : a≤t) :
    0≤exactOscillatoryTail f t :=
  (norm_nonneg _).trans (exactOscillatoryTail_bound hf hp ht)

theorem exactOscillatoryTail_antitone {f : ℝ → Mat4} {a : ℝ}
    (hf : LocallyIntervalIntegrableOnIci f a)
    (hp : ∀ z≥a,ImproperIntegrableAtTop f z) :
    AntitoneOn (exactOscillatoryTail f) (Ici a) := by
  intro t ht u hu htu
  apply csSup_le (exactOscillatoryTail_nonempty f u)
  rintro y ⟨z,hz,rfl⟩
  exact le_csSup (improper_primitive_norm_bddAbove hf hp ht) ⟨z,htu.trans hz,rfl⟩

/-- Source coefficients, with no free error-envelope fields. -/
structure UltravioletData where
  r : ℝ → ℝ
  rInf : ℝ
  Kosc : ℝ → Mat4
  Krem : ℝ → Mat4
  Gtilde : ℝ → Mat4
  xStar : ℝ
  gK : ℝ → ℝ

/-- Coefficients only. The dummy tails here never enter a PDF estimate. -/
def UltravioletData.coefficients (d : UltravioletData) : UVKernelData where
  r := d.r
  rInf := d.rInf
  Kosc := d.Kosc
  Krem := d.Krem
  Gtilde := d.Gtilde
  xStar := d.xStar
  gK := d.gK
  epsOsc := fun _ => 0
  epsRem := fun _ => 0
  epsTurn := fun _ => 0

def UltravioletData.P (d : UltravioletData) : ℝ → Mat4 := d.coefficients.P

def UltravioletData.epsOsc (d : UltravioletData) : ℝ → ℝ :=
  exactOscillatoryTail d.coefficients.KoscRot

def UltravioletData.epsRem (d : UltravioletData) (t : ℝ) : ℝ :=
  ∫ u in Ici t,‖d.Krem u‖

def UltravioletData.epsTurn (d : UltravioletData) (t : ℝ) : ℝ :=
  ∫ u in Ici t,|d.r u-d.rInf|/u

def UltravioletData.epsUV (d : UltravioletData) (t : ℝ) : ℝ :=
  d.epsOsc t+d.epsRem t+d.epsTurn t

/-- Exact substitution, rather than replacement by arbitrary larger bounds. -/
def UltravioletData.toUV (d : UltravioletData) : UVKernelData :=
  { d.coefficients with epsOsc := d.epsOsc, epsRem := d.epsRem, epsTurn := d.epsTurn }

/-- Ultraviolet tail and regularity hypotheses for the symplectic evolution.
The physical generator is locally integrable and the combined tail tends to zero. -/
structure UltravioletHypotheses (d : UltravioletData) (xMin cK : ℝ) : Prop where
  xMin_pos : 0<xMin
  cK_nonneg : 0≤cK
  rInf_ne_zero : d.rInf ≠ 0
  xStar_mem : xMin≤d.xStar
  turnLocallyIntegrable : LocallyIntervalIntegrableOnIci (fun u => d.r u/u) xMin
  oscillatoryLocallyIntegrable : LocallyIntervalIntegrableOnIci d.coefficients.KoscRot xMin
  r_tends : Tendsto d.r atTop (𝓝 d.rInf)
  decomposition : ∀ x≥xMin,d.Gtilde x=
    (d.r x/(2*x)) • BS4.kBS4+(1/x) • d.Kosc x+d.Krem x
  oscillatoryPrimitiveExists : ∀ x≥xMin,ImproperIntegrableAtTop d.coefficients.KoscRot x
  remIntegrable : IntegrableOn d.Krem (Ici xMin)
  turnIntegrable : IntegrableOn (fun u => |d.r u-d.rInf|/u) (Ici xMin)
  epsUV_tends : Tendsto d.epsUV atTop (𝓝 (0:ℝ))
  multiplierEnvelope : ∀ u≥xMin,‖d.P u‖*
    (‖d.coefficients.KoscRot u‖+‖d.coefficients.KremRot u‖)≤d.gK u
  multiplierNonneg : ∀ u≥xMin,0≤d.gK u
  multiplierIntegrable : IntegrableOn d.gK (Ici xMin)
  multiplierTail : ∀ t≥xMin,(∫ u in Ici t,d.gK u)≤cK*(d.epsOsc t+d.epsRem t)
  rawLocallyIntegrable : LocallyIntegrableOn d.coefficients.rawGenerator (Ioi (0:ℝ)) volume
  rawHamiltonian : ∀ᵐ t,0<t → (d.coefficients.rawGenerator t).transpose*omega4+
    omega4*d.coefficients.rawGenerator t=0

end Inflation

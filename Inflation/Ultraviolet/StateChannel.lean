import Inflation.Ultraviolet.TailBounds
import Inflation.Ultraviolet.Propagator

/-! Ultraviolet covariance convergence and channel periodicity, equations (45)-(47).
The exact B5 tails, general coupling profile, independent BD boundary
problem and both state/channel estimates refer to ONE constructed raw flow. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- Conclusions for one normalized fundamental matrix and one mode family. -/
structure StateChannelConclusion (d : UltravioletData) (a : ℝ)
    (W : ℝ → Mat4) (M : ℝ → PositiveModes) : Prop where
  rawAC : LocallyACMatrixOnIoi W 0
  rawODE : ∀ᵐ x,0<x → HasDerivAt W (d.toUV.rawGenerator x*W x) x
  symplectic : ∀ x>0,IsPaperSymplectic (W x)
  normalized : Tendsto (fun x => (d.toUV.rawFrame x)⁻¹*W x) atTop (𝓝 (1:Mat4))
  independentBD : GeneralUVPositiveFrequencyBoundary d.toUV M
  uniqueBD : ∀ B,GeneralUVPositiveFrequencyBoundary d.toUV B → ∀ x>0,B x=M x
  BDCovariance : ∀ x>0,modeCovariance (M x)=symplecticVacuumCovariance (W x)
  BDNormalization : ∀ x>0,
    (M x).conjTranspose*complexify4 omega4*M x=(-Complex.I) • (1:CMat2) ∧
    (M x).transpose*complexify4 omega4*M x=0
  rawPropagator : RawPropagatorBoundary d.toUV.rawGenerator (fundamentalFlow W)
  uniquePropagator : ∀ S,RawPropagatorBoundary d.toUV.rawGenerator S →
    ∀ x>0,∀ t>0,S x t=fundamentalFlow W x t
  flowComposition : ∀ x t u : ℝ,0<t →
    fundamentalFlow W x t*fundamentalFlow W t u=fundamentalFlow W x u
  exactBDTransport : ∀ x>0,∀ t>0,
    fundamentalFlow W x t*modeCovariance (M t)*(fundamentalFlow W x t).transpose=modeCovariance (M x)
  uncertainty : ∀ x>0,(covariance4Uncertainty (modeCovariance (M x))).PosSemidef
  /-- Sigma and the fixed VE are independent. All constants are outside the
  quantifier over preparation t. No rate 1/t is assumed. -/
  quantitative : ∀ VE : Mat2,VE.PosSemidef →
    ∀ (Sigma : ℝ → Mat4) (epsIn : ℝ → ℝ),
      (∀ t≥a,‖Sigma t-(1/2:ℝ) • (1:Mat4)‖≤epsIn t) →
      Tendsto epsIn atTop (𝓝 (0:ℝ)) → ∀ x>0,
      ∃ C Cy Csigma t0 : ℝ,0≤C ∧ 0≤Cy ∧ 0≤Csigma ∧ 0<t0 ∧ x≤t0 ∧
        ∀ t≥t0,
          (|flowResponse W x (periodShift d.rInf t)-flowResponse W x t|+
            |Matrix.det (flowNoise W VE x (periodShift d.rInf t))-Matrix.det (flowNoise W VE x t)|≤C*d.epsUV t) ∧
          (|flowResponse W x (periodShift d.rInf t)-flowResponse W x t|+
            |Real.sqrt (Matrix.det (flowNoise W VE x (periodShift d.rInf t)))-
              Real.sqrt (Matrix.det (flowNoise W VE x t))|≤Cy*d.epsUV t) ∧
          ‖fundamentalFlow W x t*Sigma t*(fundamentalFlow W x t).transpose-modeCovariance (M x)‖≤
            Csigma*(d.epsUV t+epsIn t)
  covarianceConvergence : ∀ (Sigma : ℝ → Mat4) (epsIn : ℝ → ℝ),
    (∀ t≥a,‖Sigma t-(1/2:ℝ) • (1:Mat4)‖≤epsIn t) →
    Tendsto epsIn atTop (𝓝 (0:ℝ)) → ∀ x>0,
    Tendsto (fun t => fundamentalFlow W x t*Sigma t*(fundamentalFlow W x t).transpose)
      atTop (𝓝 (modeCovariance (M x)))
  channelPhysicality : ∀ VE : Mat2,IsQuantumCovariance VE → ∀ x>0,∀ t>0,
    (msGaussianCPMatrix (systemBlock (fundamentalFlow W x t))
      (environmentBlock (fundamentalFlow W x t)) VE).PosSemidef

/-- Complete fixed-background/fixed-final current Theorem 1 with exact tails and
independently characterized unique BD modes. General locally-L1 raw dynamics. -/
theorem ultraviolet_state_channel (d : UltravioletData) {a cK : ℝ}
    (h : UltravioletHypotheses d a cK) :
    ∃ W : ℝ → Mat4,∃ M : ℝ → PositiveModes,StateChannelConclusion d a W M := by
  have hu := h.toUVHypotheses
  obtain ⟨W,hW,hdW,hSym,htW,hUnc,hState,hPeriod,hCP⟩ :=
    uv_L1_global_state_channel hu h.rawLocallyIntegrable h.rawHamiltonian
  let M := fun x => complexify4 (W x)*positiveFrequencyFrame
  refine ⟨W,M,{
    rawAC := hW
    rawODE := hdW
    symplectic := hSym
    normalized := htW
    independentBD := general_positiveFrequency_exists d.toUV hW hdW htW
    uniqueBD := ?_
    BDCovariance := ?_
    BDNormalization := ?_
    rawPropagator := general_raw_flow_boundary hW hdW hSym
    uniquePropagator := ?_
    flowComposition := ?_
    exactBDTransport := ?_
    uncertainty := ?_
    quantitative := ?_
    covarianceConvergence := ?_
    channelPhysicality := hCP }⟩
  · intro B hB x hx
    exact (general_positiveFrequency_unique d.toUV hW hdW h.rawHamiltonian htW hB x hx).1
  · intro x _
    exact positiveFrequency_covariance (W x)
  · intro x hx
    exact positiveFrequency_transport_normalization (hSym x hx)
  · intro S hS
    exact general_raw_flow_unique hW hdW hSym h.rawHamiltonian hS
  · intro x t u ht
    exact general_raw_flow_composition hSym x u ht
  · intro x hx t ht
    simpa only [M,positiveFrequency_covariance] using general_raw_vacuum_transport hSym x ht
  · intro x hx
    simpa only [M,positiveFrequency_covariance] using hUnc x hx
  · intro VE hVE Sigma epsIn hIn hEps x hx
    obtain ⟨C,hC,hp⟩ := hPeriod VE hVE x hx
    obtain ⟨Cs,bs,hCs,hbs,hs,_⟩ := hState Sigma epsIn hIn hEps x hx
    obtain ⟨bp,hbp⟩ := eventually_atTop.mp hp
    let t0 := max (max bs bp) (max x 1)
    have ht0 : 0<t0 := lt_of_lt_of_le (by norm_num : (0:ℝ)<1)
      ((le_max_right x 1).trans (le_max_right _ _))
    refine ⟨C,(1+environmentSymplecticEigenvalue VE)*C,Cs,t0,hC,
      mul_nonneg (by have hn := Real.sqrt_nonneg (Matrix.det VE); unfold environmentSymplecticEigenvalue; linarith) hC,
      hCs,ht0,(le_max_left x 1).trans (le_max_right _ _),?_⟩
    intro t ht
    have htb : bs≤t := ((le_max_left bs bp).trans (le_max_left _ _)).trans ht
    have htp : bp≤t := ((le_max_right bs bp).trans (le_max_left _ _)).trans ht
    have hpos : 0<t := ht0.trans_le ht
    have hsp : 0<periodShift d.rInf t := hpos.trans_le (periodShift_ge h.rInf_ne_zero hpos.le)
    have hdet := hbp t htp
    have htau : |flowResponse W x (periodShift d.rInf t)-flowResponse W x t|≤C*d.epsUV t :=
      (le_add_of_nonneg_right (abs_nonneg _)).trans hdet
    have hy := general_flow_y_lipschitz VE hSym hx hsp hpos
    have hysum : |flowResponse W x (periodShift d.rInf t)-flowResponse W x t|+
        |Real.sqrt (Matrix.det (flowNoise W VE x (periodShift d.rInf t)))-Real.sqrt (Matrix.det (flowNoise W VE x t))|≤
        ((1+environmentSymplecticEigenvalue VE)*C)*d.epsUV t := by
      calc
        _ ≤ (1+environmentSymplecticEigenvalue VE)*|flowResponse W x (periodShift d.rInf t)-flowResponse W x t| := by nlinarith [hy]
        _ ≤ (1+environmentSymplecticEigenvalue VE)*(C*d.epsUV t) :=
          mul_le_mul_of_nonneg_left htau (by unfold environmentSymplecticEigenvalue; positivity)
        _ = _ := by ring
    refine ⟨hdet,hysum,?_⟩
    simpa only [M,positiveFrequency_covariance,UltravioletData.toUV,UVKernelData.epsUV,UltravioletData.epsUV] using hs t htb
  · intro Sigma epsIn hIn hEps x hx
    obtain ⟨_,_,_,_,_,ht⟩ := hState Sigma epsIn hIn hEps x hx
    simpa only [M,positiveFrequency_covariance] using ht

end Inflation

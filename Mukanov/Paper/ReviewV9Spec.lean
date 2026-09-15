import Mukanov.QSI.NoiseCP
import Mukanov.Persistent.UVStateChannelCompletion

namespace Mukanov.PaperSpecV9
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- The sharp estimate includes singular matrices. -/
def DeterminantContinuity : Prop := ∀ A D : Mat2,
  |Matrix.det A-Matrix.det D| ≤ (‖A‖+‖D‖)*‖A-D‖

theorem determinantContinuity_checked : DeterminantContinuity := det2_difference_opNorm

/-- Phase is fixed by the manuscript integral and the actual logarithmic shift. -/
def PhasePeriodicity : Prop := ∀ (d : UVKernelData) (xMin cK t : ℝ),
  UVHypotheses d xMin cK → xMin ≤ t →
    |d.theta (t*Real.exp (2*Real.pi/|d.rInf|))-d.theta t-
      (d.rInf/2)*(2*Real.pi/|d.rInf|)| ≤ d.epsTurn t/2

theorem phasePeriodicity_checked : PhasePeriodicity := by
  intro d xMin cK t h ht
  exact theta_onePeriod_error h ht

/-- General preparations, the SAME canonical tail, and a common threshold for
state, response, determinant-noise, amplitude-noise, and uncertainty transport. -/
def ContinuousStateChannel : Prop :=
  ∀ (d : UVKernelData) (xMin cK a : ℝ) (h : UVHypotheses d xMin cK) (ha : xMin ≤ a)
    (hsmall : ∀ t∈Ici a,‖d.P t‖ ≤ (1/2:ℝ))
    (hr : AEStronglyMeasurable d.KremRot (volume.restrict (Ici a)))
    (hm : AEStronglyMeasurable
      (fun t => nearIdentityGenerator (d.P t) (d.KoscRot t) (d.KremRot t))
      (volume.restrict (Ici a)))
    (hco : ContinuousOn d.KoscRot (Ioi xMin))
    (hcL : ContinuousOn
      (fun t => nearIdentityGenerator (d.P t) (d.KoscRot t) (d.KremRot t)) (Ioi a))
    (hK : ∀ t>a,(d.KoscRot t+d.KremRot t).transpose*omega4+
      omega4*(d.KoscRot t+d.KremRot t)=0)
    (hTheta : ContinuousOn (fun u => d.r u/u) (Ioi xMin))
    (hcRaw : ContinuousOn d.rawGenerator (Ioi 0))
    (hRaw : ∀ t>0,(d.rawGenerator t).transpose*omega4+omega4*d.rawGenerator t=0)
    (Sigma : ℝ → Mat4) (eps : ℝ → ℝ)
    (hIn : ∀ t ≥ xMin,‖Sigma t-(1/2:ℝ) • (1:Mat4)‖ ≤ eps t)
    (hEps : Tendsto eps atTop (𝓝 0)) (VE : Mat2) (hVE : VE.PosSemidef) (x : ℝ), 0<x →
    let hL := uv_transformed_generator_integrable h ha hsmall hr hm
    let F := dressedFundamental a d.P d.KoscRot d.KremRot hL
    ∃ c : ℝ, ∃ W : ℝ → Mat4, 0<c ∧ c<x ∧ c ≤ a ∧
      (∀ u>c,HasDerivAt W (d.rawGenerator u*W u) u) ∧
      (∀ u>c,IsPaperSymplectic (W u)) ∧
      (∀ u>a,W u=d.freeFrame u*bsRotation4 (d.theta u)*F u) ∧
      (covariance4Uncertainty ((1/2:ℝ) • (W x*(W x).transpose))).PosSemidef ∧
      (∃ C CS Cy b : ℝ,0 ≤ C ∧ 0 ≤ CS ∧ 0 ≤ Cy ∧ x<b ∧ ∀ t ≥ b,
        |flowResponse W x (periodShift d.rInf t)-flowResponse W x t|+
          |Matrix.det (flowNoise W VE x (periodShift d.rInf t))-Matrix.det (flowNoise W VE x t)|
           ≤  C*d.epsUV t ∧
        ‖fundamentalFlow W x t*Sigma t*(fundamentalFlow W x t).transpose-
          (1/2:ℝ) • (W x*(W x).transpose)‖ ≤ CS*(d.epsUV t+eps t) ∧
        |Real.sqrt (Matrix.det (flowNoise W VE x (periodShift d.rInf t)))-
          Real.sqrt (Matrix.det (flowNoise W VE x t))| ≤ Cy*d.epsUV t ∧
        ((covariance4Uncertainty (Sigma t)).PosSemidef →
          (covariance4Uncertainty (fundamentalFlow W x t*Sigma t*
            (fundamentalFlow W x t).transpose)).PosSemidef)) ∧
      Tendsto (fun t => fundamentalFlow W x t*Sigma t*(fundamentalFlow W x t).transpose) atTop
        (𝓝 ((1/2:ℝ) • (W x*(W x).transpose)))

theorem continuousStateChannel_checked : ContinuousStateChannel := by
  intro d xMin cK a h ha hsmall hr hm hco hcL hK hTheta hcRaw hRaw Sigma eps hIn hEps VE hVE x hx
  dsimp only
  obtain ⟨c,W,hc0,hcx,hca,hd,hs,he,hu,hQ,hphys,hlim,hy⟩ :=
    uv_continuous_state_channel h ha hsmall hr hm hco hcL hK hTheta hcRaw hRaw
      Sigma eps hIn hEps VE hVE x hx
  obtain ⟨C,CS,b0,hC,hCS,hb⟩ := hu.quantitativeBounds
  obtain ⟨b1,hyb⟩ := eventually_atTop.mp hy
  let Cy := environmentSymplecticEigenvalue VE*(8*uvLinearConstant cK*‖W x‖^2)
  have hCy : 0 ≤ Cy := by
    have hck := h.cK_nonneg
    dsimp [Cy,environmentSymplecticEigenvalue,uvLinearConstant]
    positivity
  let b := max (max b0 b1) (x+1)
  have hxb : x<b := by dsimp [b]; linarith [le_max_right (max b0 b1) (x+1)]
  refine ⟨c,W,hc0,hcx,hca,hd,hs,he,hQ,?_,hlim⟩
  refine ⟨C,CS,Cy,b,hC,hCS,hCy,hxb,?_⟩
  intro t ht
  have ht0 : b0 ≤ t := (le_max_left b0 b1).trans ((le_max_left (max b0 b1) (x+1)).trans ht)
  have ht1 : b1 ≤ t := (le_max_right b0 b1).trans ((le_max_left (max b0 b1) (x+1)).trans ht)
  exact ⟨(hb t ht0).1,(hb t ht0).2,hyb t ht1,
    hphys t (hcx.trans (hxb.trans_le ht))⟩

def LocalFreeDeterminant : Prop := ∀ (S : Mat4) (t : ℝ),
  Matrix.det (systemBlock (S*(Real.cos t • (1:Mat4)-Real.sin t • omega4)))=
    Matrix.det (systemBlock S)

theorem localFreeDeterminant_checked : LocalFreeDeterminant := systemDet_mul_freeRotation

def ArbitraryUncertainty : Prop := ∀ S V : Mat4,
  S*omega4*S.transpose=omega4 → (covariance4Uncertainty V).PosSemidef →
    (covariance4Uncertainty (S*V*S.transpose)).PosSemidef

theorem arbitraryUncertainty_checked : ArbitraryUncertainty := by
  intro S V hS hV
  exact covariance4_uncertainty_transport hS hV

/-- Noise composition refers to the existing entrywise Bochner integral. -/
def ActualQSINoiseComposition : Prop := ∀ (mu N h : ℝ) (D : Mat2),
  qsiNoise mu (N+h) D=qsiNoise mu h D+
    qsiXMatrix mu h*qsiNoise mu N D*(qsiXMatrix mu h).transpose

theorem actualQSINoiseComposition_checked : ActualQSINoiseComposition := qsiNoise_semigroup

/-- Nonnegative-time CP, conditional only on the microscopic diffusion defect.
No normal bosonic channel or Hankel diffusion construction is asserted here. -/
def ActualQSICP : Prop := ∀ (mu N : ℝ) (D : Mat2) (hD : D.IsSymm), 0 ≤ N →
  (complexify2 D+(3*Complex.I/2) • complexify2 Mat2.omega).PosSemidef →
    (complexify2 (qsiNoise mu N D)+(Complex.I/2) • complexify2
      (Mat2.omega-qsiXMatrix mu N*Mat2.omega*(qsiXMatrix mu N).transpose)).PosSemidef

theorem actualQSICP_checked : ActualQSICP := by
  intro mu N D hD hN hCP
  exact qsiPatchGaussianData_cp mu N D hD hN hCP

end Mukanov.PaperSpecV9

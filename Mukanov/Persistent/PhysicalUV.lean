import Mukanov.Persistent.UVStateChannelCompletion

namespace Mukanov
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- Quantum uncertainty supplies the real PSD condition; no vacuum substitution. -/
theorem quantum_covariance_real_psd {V : Mat2} (hs : V.IsSymm)
    (hq : IsQuantumCovariance V) : V.PosSemidef := by
  let Phi : GaussianChannel1 := ⟨⟨0,V,hs⟩⟩
  have hcp : Phi.Physical := by
    simpa [GaussianChannel1.Physical,IsGaussianCP,gaussianCPMatrix,Phi,
      Mat2.mul,Mat2.transpose,IsQuantumCovariance,covarianceUncertaintyMatrix] using hq
  exact GaussianChannel1.physical_implies_noisePSD Phi hcp

/-- The same constructed flow carries the quantitative invariants AND finite
Gaussian matrix CP for a physical one-mode environment. -/
theorem uv_physical_state_channel {d : UVKernelData} {xMin cK a : ℝ}
    (h : UVHypotheses d xMin cK) (ha : xMin ≤ a)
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
    (hEps : Tendsto eps atTop (𝓝 0)) (VE : Mat2) (hsVE : VE.IsSymm) (hqVE : IsQuantumCovariance VE)
    (x : ℝ) (hx : 0<x) :
    let hL := uv_transformed_generator_integrable h ha hsmall hr hm
    let F := dressedFundamental a d.P d.KoscRot d.KremRot hL
    ∃ c : ℝ, ∃ W : ℝ → Mat4, 0<c ∧ c<x ∧ c ≤ a ∧
      (∀ u>c,HasDerivAt W (d.rawGenerator u*W u) u) ∧
      (∀ u>c,IsPaperSymplectic (W u)) ∧
      (∀ u>a,W u=restoredFundamental d.rawFrame F u) ∧
      UVStateChannelConclusion d (constructedUVData W Sigma VE eps) x ∧
      (covariance4Uncertainty (symplecticVacuumCovariance (W x))).PosSemidef ∧
      (∀ t>c,(covariance4Uncertainty (Sigma t)).PosSemidef →
        (covariance4Uncertainty ((constructedUVData W Sigma VE eps).covariance x t)).PosSemidef) ∧
      Tendsto (fun t => (constructedUVData W Sigma VE eps).covariance x t) atTop
        (𝓝 (symplecticVacuumCovariance (W x))) ∧
      (∀ᶠ t in atTop,
        |Real.sqrt (Matrix.det (flowNoise W VE x (periodShift d.rInf t)))-
          Real.sqrt (Matrix.det (flowNoise W VE x t))|  ≤
            (environmentSymplecticEigenvalue VE*(8*uvLinearConstant cK*‖W x‖^2))*d.epsUV t) ∧
      (∀ t>c,(msGaussianCPMatrix (systemBlock (fundamentalFlow W x t))
        (environmentBlock (fundamentalFlow W x t)) VE).PosSemidef) := by
  have hVE := quantum_covariance_real_psd hsVE hqVE
  obtain ⟨c,W,hc0,hcx,hca,hd,hs,he,hu,hQ,htrans,htend,hamp⟩ :=
    uv_continuous_state_channel h ha hsmall hr hm hco hcL hK hTheta hcRaw hRaw
      Sigma eps hIn hEps VE hVE x hx
  refine ⟨c,W,hc0,hcx,hca,hd,hs,he,hu,hQ,htrans,htend,hamp,?_⟩
  intro t ht
  exact ms_gaussian_cp_of_paperSymplectic
    (paperSymplectic_mul (hs x hcx) (paperSymplectic_inverse (hs t ht))) hqVE

end Mukanov

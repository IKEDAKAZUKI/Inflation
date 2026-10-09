import Mukanov.Persistent.GeneralUVPositiveFrequency

/-! The canonical flow is identified with the independent raw initial-value
problem. All identities retain the same W and hold on the positive domain. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

def RawPropagatorBoundary (K : ℝ → Mat4) (S : ℝ → ℝ → Mat4) : Prop :=
  ∀ t>0,LocallyACMatrixOnIoi (fun x => S x t) 0 ∧
    (∀ᵐ x,0<x → HasDerivAt (fun u => S u t) (K x*S x t) x) ∧ S t t=1

theorem general_raw_flow_boundary {K W : ℝ → Mat4}
    (hW : LocallyACMatrixOnIoi W 0)
    (hdW : ∀ᵐ x,0<x → HasDerivAt W (K x*W x) x)
    (hSym : ∀ x>0,IsPaperSymplectic (W x)) :
    RawPropagatorBoundary K (fundamentalFlow W) := by
  intro t ht
  refine ⟨?_,?_,?_⟩
  · intro b c hb hc
    exact ac_matrix_mul (hW b c hb hc) (ac_constant ((W t)⁻¹) b c)
  · filter_upwards [hdW] with x hx
    intro hx0
    simpa only [fundamentalFlow,mul_assoc] using (hx hx0).mul_const ((W t)⁻¹)
  · exact paperSymplectic_mul_inv (hSym t ht)

theorem general_raw_flow_symplectic {W : ℝ → Mat4}
    (hSym : ∀ x>0,IsPaperSymplectic (W x)) {x t : ℝ} (hx : 0<x) (ht : 0<t) :
    IsPaperSymplectic (fundamentalFlow W x t) :=
  paperSymplectic_mul (hSym x hx) (paperSymplectic_inverse (hSym t ht))

theorem general_raw_flow_unique {K W : ℝ → Mat4}
    (hW : LocallyACMatrixOnIoi W 0)
    (hdW : ∀ᵐ x,0<x → HasDerivAt W (K x*W x) x)
    (hSym : ∀ x>0,IsPaperSymplectic (W x))
    (hHam : ∀ᵐ x,0<x → (K x).transpose*omega4+omega4*K x=0)
    {S : ℝ → ℝ → Mat4} (hS : RawPropagatorBoundary K S) :
    ∀ x>0,∀ t>0,S x t=fundamentalFlow W x t := by
  intro x hx t ht
  have hf := general_raw_flow_boundary hW hdW hSym t ht
  have hs := hS t ht
  symm
  apply ac_hamiltonian_initial_unique (hf.1 t x ht hx) (hs.1 t x ht hx)
    (hf.2.1.mono (fun u hu hm => hu (positive_of_mem_uIcc ht hx hm)))
    (hs.2.1.mono (fun u hu hm => hu (positive_of_mem_uIcc ht hx hm)))
    (hHam.mono (fun u hu hm => hu (positive_of_mem_uIcc ht hx hm)))
    (general_raw_flow_symplectic hSym hx ht)
  rw [hf.2.2,hs.2.2]

theorem general_raw_flow_composition {W : ℝ → Mat4}
    (hSym : ∀ x>0,IsPaperSymplectic (W x)) (x u : ℝ) {t : ℝ} (ht : 0<t) :
    fundamentalFlow W x t*fundamentalFlow W t u=fundamentalFlow W x u := by
  unfold fundamentalFlow
  calc
    _ = W x*((W t)⁻¹*W t)*(W u)⁻¹ := by noncomm_ring
    _ = _ := by rw [paperSymplectic_inv_mul (hSym t ht)]; simp

/-- Exact Bunch-Davies covariance transport, source equation 48. -/
theorem general_raw_vacuum_transport {W : ℝ → Mat4}
    (hSym : ∀ x>0,IsPaperSymplectic (W x)) (x : ℝ) {t : ℝ} (ht : 0<t) :
    fundamentalFlow W x t*symplecticVacuumCovariance (W t)*(fundamentalFlow W x t).transpose=
      symplecticVacuumCovariance (W x) := by
  have he : fundamentalFlow W x t*W t=W x := by
    unfold fundamentalFlow
    rw [mul_assoc,paperSymplectic_inv_mul (hSym t ht),mul_one]
  unfold symplecticVacuumCovariance
  simp only [Matrix.mul_smul,Matrix.smul_mul]
  congr 1
  calc
    _ = (fundamentalFlow W x t*W t)*(fundamentalFlow W x t*W t).transpose := by
      rw [Matrix.transpose_mul]
      noncomm_ring
    _ = _ := by rw [he]

/-- The one-environment y estimate is global, including rank-changing points.
It implies the regular-stratum clause in the PDF. -/
theorem general_flow_y_lipschitz {W : ℝ → Mat4} (VE : Mat2)
    (hSym : ∀ x>0,IsPaperSymplectic (W x))
    {x s t : ℝ} (hx : 0<x) (hs : 0<s) (ht : 0<t) :
    |Real.sqrt (Matrix.det (flowNoise W VE x s))-Real.sqrt (Matrix.det (flowNoise W VE x t))|≤
      environmentSymplecticEigenvalue VE*|flowResponse W x s-flowResponse W x t| := by
  unfold flowNoise flowResponse
  rw [msChannelNoise_y_identity (paperSymplectic_topLeft (general_raw_flow_symplectic hSym hx hs)),
    msChannelNoise_y_identity (paperSymplectic_topLeft (general_raw_flow_symplectic hSym hx ht))]
  exact one_environment_noise_amplitude_lipschitz (Real.sqrt_nonneg _)

end Mukanov

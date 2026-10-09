import Inflation.Bosonic.AllRankPreparedMoments

section


/-! Strict positivity of the SAME physical two-mode covariance and its real
reference-momentum reversal. The reversed matrix is positive definite as a real
matrix, without assuming the partially transposed operator is positive. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Inflation.Bosonic
open InnerProductSpace
open scoped ComplexOrder

lemma complex_psd_pairing_square {J : Type*} [Fintype J]
    (H : Matrix J J ℂ) (hH : H.PosSemidef) (x y : J → ℂ) :
    ‖H.mulVec y ⬝ᵥ star x‖^2 ≤
      (H.mulVec x ⬝ᵥ star x).re*(H.mulVec y ⬝ᵥ star y).re := by
  letI : SeminormedAddCommGroup (J → ℂ) := Matrix.toSeminormedAddCommGroup H hH
  letI : InnerProductSpace ℂ (J → ℂ) := Matrix.toInnerProductSpace H hH
  have hp := inner_mul_inner_self_le (𝕜 := ℂ) x y
  rw [norm_inner_symm y x] at hp
  have hi (u v : J → ℂ) : inner ℂ u v = H.mulVec v ⬝ᵥ star u := rfl
  rw [hi x y,hi x x,hi y y] at hp
  convert! hp using 1 <;> simp only [pow_two] <;> rfl

/-- A zero diagonal form of a positive Hermitian matrix gives its actual kernel. -/
lemma complex_psd_zero_form_kernel {J : Type*} [Fintype J] [DecidableEq J]
    (H : Matrix J J ℂ) (hH : H.PosSemidef) (x : J → ℂ)
    (hx : (H.mulVec x ⬝ᵥ star x).re=0) : H.mulVec x=0 := by
  funext i
  have hp := complex_psd_pairing_square H hH (Pi.single i 1) x
  rw [hx,mul_zero] at hp
  have hs : ‖H.mulVec x i‖^2 ≤ 0 := by
    simpa [dotProduct,Pi.single_apply] using hp
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (H.mulVec x i)])

lemma uncertainty_real_pairing (V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (x : (Fin 2 × Fin 2) → ℝ) :
    ((fockUncertaintyMatrix V).mulVec (fun i => (x i : ℂ)) ⬝ᵥ star (fun i => (x i : ℂ))).re =
      x ⬝ᵥ V.mulVec x := by
  simp [fockUncertaintyMatrix,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two]
  ring

lemma uncertainty_mulVec_im (V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (x : (Fin 2 × Fin 2) → ℝ) (i : Fin 2 × Fin 2) :
    ((fockUncertaintyMatrix V).mulVec (fun j => (x j : ℂ)) i).im = (Inflation.omega4.mulVec x i)/2 := by
  simp [fockUncertaintyMatrix,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two]
  ring

lemma omega4_negative_left_inverse : (-Inflation.omega4)*Inflation.omega4=1 := by
  ext ⟨s,i⟩ ⟨t,j⟩
  fin_cases s <;> fin_cases i <;> fin_cases t <;> fin_cases j <;>
    norm_num [Inflation.omega4,Mat2.omega,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]

lemma omega4_kernel_trivial (x : (Fin 2 × Fin 2) → ℝ) (hx : Inflation.omega4.mulVec x=0) : x=0 := by
  have h := congrArg (fun y => (-Inflation.omega4).mulVec y) hx
  rwa [Matrix.mulVec_mulVec,omega4_negative_left_inverse,Matrix.one_mulVec,Matrix.mulVec_zero] at h

/-- Canonical uncertainty eliminates every null vector of the real covariance. -/
theorem physical_real_covariance_posDef (V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (hV : V.PosSemidef) (hU : (fockUncertaintyMatrix V).PosSemidef) : V.PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨hV.isHermitian,?_⟩
  intro x hx
  have hp := hV.dotProduct_mulVec_nonneg x
  by_contra! hnot
  have hz : star x ⬝ᵥ V.mulVec x=0 := le_antisymm hnot hp
  have hc : ((fockUncertaintyMatrix V).mulVec (fun i => (x i : ℂ)) ⬝ᵥ
      star (fun i => (x i : ℂ))).re=0 := by
    rw [uncertainty_real_pairing]
    simpa only [star_trivial] using hz
  have hk := complex_psd_zero_form_kernel (fockUncertaintyMatrix V) hU (fun i => (x i : ℂ)) hc
  have ho : Inflation.omega4.mulVec x=0 := by
    funext i
    have hi := congrArg Complex.im (congrFun hk i)
    rw [uncertainty_mulVec_im] at hi
    change Inflation.omega4.mulVec x i/2=0 at hi
    change Inflation.omega4.mulVec x i=0
    linarith
  exact hx (omega4_kernel_trivial x ho)

/-- Every actual finite-energy density has strictly positive intrinsic covariance. -/
theorem finite_energy_covariance_posDef (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) : Matrix.PosDef (finiteEnergyCovariance rho he) :=
  physical_real_covariance_posDef _ (finite_energy_covariance_posSemidef rho he)
    (finite_energy_quantum_uncertainty rho he)

theorem mixed_fock_covariance_posDef (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator)
    {d : (Fin 2 × Fin 2) → ℝ} {V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ}
    (h : HasFockCovariance rho.operator d V) : V.PosDef :=
  physical_real_covariance_posDef _ (mixed_fock_covariance_posSemidef h)
    (mixed_fock_quantum_uncertainty rho he h)

lemma reference_momentum_flip_injective : Function.Injective referenceMomentumFlip.mulVec := by
  intro x y h
  funext i
  have hi := congrFun h i
  simp only [referenceMomentumFlip,Matrix.mulVec_diagonal] at hi
  have hs : referenceMomentumSign i ≠ 0 := by
    unfold referenceMomentumSign
    split_ifs <;> norm_num
  exact mul_left_cancel₀ hs hi

/-- Positivity here concerns the REAL reversed covariance, throughout the NPT region. -/
theorem reference_pt_real_covariance_posDef {V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ}
    (hV : V.PosDef) : (referencePTCovariance V).PosDef := by
  have h := hV.conjTranspose_mul_mul_same (B := referenceMomentumFlip) reference_momentum_flip_injective
  have ha : referenceMomentumFlip.conjTranspose=referenceMomentumFlip := by simp [referenceMomentumFlip]
  have ht : referenceMomentumFlip.transpose=referenceMomentumFlip := by simp [referenceMomentumFlip]
  rw [ha] at h
  rw [reference_pt_covariance_matrix,ht]
  exact h

theorem actual_covariance_and_reversal_posDef (rho : FockDensity (ℕ × ℕ))
    (he : HasFiniteFockEnergy rho.operator) :
    Matrix.PosDef (finiteEnergyCovariance rho he) ∧
      (referencePTCovariance (finiteEnergyCovariance rho he)).PosDef :=
  ⟨finite_energy_covariance_posDef rho he,
    reference_pt_real_covariance_posDef (finite_energy_covariance_posDef rho he)⟩

end Inflation.Bosonic

end

end

section


/-! Positive real covariance geometry for the same all-rank Gaussian outputs.
The domains and covariance identifications precede use of canonical uncertainty.
Real positivity after momentum reversal does not assert positivity of PT. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open FockTraceClass
open scoped ComplexOrder

lemma reference_momentum_flip_square : referenceMomentumFlip*referenceMomentumFlip=1 := by
  ext ⟨s,i⟩ ⟨t,j⟩
  fin_cases s <;> fin_cases i <;> fin_cases t <;> fin_cases j <;>
    norm_num [referenceMomentumFlip,referenceMomentumSign,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]

lemma reference_pt_covariance_det (V : JointPhaseMatrix) :
    Matrix.det (referencePTCovariance V)=Matrix.det V := by
  have hd := congrArg Matrix.det reference_momentum_flip_square
  simp only [Matrix.det_mul,Matrix.det_one] at hd
  rw [reference_pt_covariance_matrix,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  calc
    _ = (Matrix.det referenceMomentumFlip*Matrix.det referenceMomentumFlip)*Matrix.det V := by ring
    _ = Matrix.det V := by rw [hd,one_mul]

/-- The actual covariance stays strictly positive even when X or Y is singular. -/
theorem actual_gaussian_source_covariance_positive (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical) (n : ℝ) (hn : 0 < n) :
    (tmsvOutputCovariance Phi.toOneModeGaussianData n).PosDef ∧
      (referencePTCovariance (tmsvOutputCovariance Phi.toOneModeGaussianData n)).PosDef := by
  obtain ⟨he,hV⟩ := actual_gaussian_all_rank_source_moments C Phi hC hCP n hn
  have hp := mixed_fock_covariance_posDef (channelOutputDensity C (sourceTMSV n hn)) he hV
  exact ⟨hp,reference_pt_real_covariance_posDef hp⟩

/-- Both real determinants are positive and equal for the same actual output. -/
theorem actual_gaussian_source_reversed_determinant (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical) (n : ℝ) (hn : 0 < n) :
    0 < Matrix.det (tmsvOutputCovariance Phi.toOneModeGaussianData n) ∧
      0 < Matrix.det (referencePTCovariance (tmsvOutputCovariance Phi.toOneModeGaussianData n)) ∧
      Matrix.det (referencePTCovariance (tmsvOutputCovariance Phi.toOneModeGaussianData n)) =
        Matrix.det (tmsvOutputCovariance Phi.toOneModeGaussianData n) := by
  have h := actual_gaussian_source_covariance_positive C Phi hC hCP n hn
  exact ⟨h.1.det_pos,h.2.det_pos,reference_pt_covariance_det _⟩

/-- Same positive-h_S-prepared output, throughout all-rank and NPT regions. -/
theorem actual_hamiltonian_source_covariance_positive (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical)
    (h : Mat2) (hh : h.PosDef) (n : ℝ) (hn : 0 < n) :
    (tmsvOutputCovariance (hamiltonianInputGaussianData Phi h).toOneModeGaussianData n).PosDef ∧
      (referencePTCovariance (tmsvOutputCovariance (hamiltonianInputGaussianData Phi h).toOneModeGaussianData n)).PosDef :=
  actual_gaussian_source_covariance_positive _ _ (hamiltonian_input_gaussian_weyl C Phi hC h hh)
    (hamiltonian_input_gaussian_physical Phi hCP h hh) n hn

/-- Original full covariance, uncertainty and reversed real positivity hold together.
The PT operator's sign remains an independent entanglement diagnostic. -/
theorem actual_gaussian_source_physical_geometry (C : FockChannel ℕ ℕ) (Phi : GaussianChannel1)
    (hC : ActualGaussianWeylLaw C Phi.X Phi.Y) (hCP : Phi.Physical) (n : ℝ) (hn : 0 < n) :
    HasFiniteFockEnergy (C.sourceTMSVOutput n hn).val ∧
      HasFockCovariance (C.sourceTMSVOutput n hn).val 0 (tmsvOutputCovariance Phi.toOneModeGaussianData n) ∧
      (fockUncertaintyMatrix (tmsvOutputCovariance Phi.toOneModeGaussianData n)).PosSemidef ∧
      (referencePTCovariance (tmsvOutputCovariance Phi.toOneModeGaussianData n)).PosDef := by
  obtain ⟨he,hV⟩ := actual_gaussian_all_rank_source_moments C Phi hC hCP n hn
  exact ⟨he,hV,mixed_fock_quantum_uncertainty (channelOutputDensity C (sourceTMSV n hn)) he hV,
    (actual_gaussian_source_covariance_positive C Phi hC hCP n hn).2⟩

end Inflation.Bosonic

end

end

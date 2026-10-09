import Inflation.Bosonic.UnitaryChannels

/-! Concrete local phase channels and arbitrary-reference PT transport. -/

noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal CStarAlgebra NonUnitalContinuousFunctionalCalculus

lemma unit_modulus_star_mul {z : ℂ} (hz : ‖z‖=1) : star z*z=1 := by
  simp [Complex.star_def,RCLike.conj_mul,hz]

/-- A literal pointwise multiplier on the actual Fock Hilbert space. -/
def phaseVector {ι : Type*} (u : ι → ℂ) (hu : ∀ i,‖u i‖=1)
    (x : FockSpace ι) : FockSpace ι :=
  ⟨fun i=>u i*x i,by
    apply Memℓp.of_norm
    convert! (lp.memℓp x).norm using 1
    funext i
    exact (norm_mul _ _).trans (by rw [hu i,one_mul])⟩

@[simp] lemma phase_vector_apply {ι : Type*} (u : ι → ℂ) (hu : ∀ i,‖u i‖=1)
    (x : FockSpace ι) (i : ι) : phaseVector u hu x i=u i*x i := rfl

lemma phase_vector_norm {ι : Type*} (u : ι → ℂ) (hu : ∀ i,‖u i‖=1)
    (x : FockSpace ι) : ‖phaseVector u hu x‖=‖x‖ := by
  have h1 := lp.norm_rpow_eq_tsum (by norm_num : 0<(2:ℝ≥0∞).toReal) (phaseVector u hu x)
  have h2 := lp.norm_rpow_eq_tsum (by norm_num : 0<(2:ℝ≥0∞).toReal) x
  have he : ‖phaseVector u hu x‖^2=‖x‖^2 := by
    have h1a : ‖phaseVector u hu x‖^2=∑' i,‖x i‖^2 := by simpa [phaseVector,norm_mul,hu] using h1
    have h2a : ‖x‖^2=∑' i,‖x i‖^2 := by simpa using h2
    exact h1a.trans h2a.symm
  nlinarith [norm_nonneg (phaseVector u hu x),norm_nonneg x]

/-- The inverse is the conjugate phase. No infinite operator series with
non-summable diagonal weights is used to define this bounded unitary. -/
def fockPhaseUnitary {ι : Type*} (u : ι → ℂ) (hu : ∀ i,‖u i‖=1) :
    FockSpace ι ≃ₗᵢ[ℂ] FockSpace ι where
  toFun := phaseVector u hu
  invFun := phaseVector (fun i=>star (u i)) (by intro i;simpa using hu i)
  left_inv x := by
    apply lp.ext
    funext i
    change star (u i)*(u i*x i)=x i
    rw [← mul_assoc,unit_modulus_star_mul (hu i),one_mul]
  right_inv x := by
    apply lp.ext
    funext i
    change u i*(star (u i)*x i)=x i
    rw [← mul_assoc,mul_comm (u i) (star (u i)),unit_modulus_star_mul (hu i),one_mul]
  map_add' x y := by
    apply lp.ext
    funext i
    change u i*(x i+y i)=u i*x i+u i*y i
    ring
  map_smul' z x := by
    apply lp.ext
    funext i
    change u i*(z*x i)=z*(u i*x i)
    ring
  norm_map' := phase_vector_norm u hu

@[simp] lemma fock_phase_unitary_apply {ι : Type*} (u : ι → ℂ) (hu : ∀ i,‖u i‖=1)
    (x : FockSpace ι) (i : ι) : fockPhaseUnitary u hu x i=u i*x i := rfl

@[simp] lemma fock_phase_unitary_symm_apply {ι : Type*} (u : ι → ℂ) (hu : ∀ i,‖u i‖=1)
    (x : FockSpace ι) (i : ι) : (fockPhaseUnitary u hu).symm x i=star (u i)*x i := rfl

lemma fock_phase_ket {ι : Type*} [DecidableEq ι] (u : ι → ℂ) (hu : ∀ i,‖u i‖=1) (j : ι) :
    fockPhaseUnitary u hu (ket j)=u j • ket j := by
  apply lp.ext
  funext i
  simp only [fock_phase_unitary_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,ket_apply]
  by_cases h : j=i <;> simp [h]

lemma fock_phase_symm_ket {ι : Type*} [DecidableEq ι]
    (u : ι → ℂ) (hu : ∀ i,‖u i‖=1) (j : ι) :
    (fockPhaseUnitary u hu).symm (ket j)=star (u j) • ket j := by
  apply lp.ext
  funext i
  simp only [fock_phase_unitary_symm_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,ket_apply]
  by_cases h : j=i <;> simp [h]

/-- Actual matrix coefficients of the conjugated operator, for ALL inputs. -/
theorem fock_phase_channel_coefficient {ι : Type*} [DecidableEq ι]
    (u : ι → ℂ) (hu : ∀ i,‖u i‖=1) (T : FockOperator ι) (i j : ι) :
    inner ℂ (ket i) (fockUnitaryChannel (fockPhaseUnitary u hu) T (ket j))=
      (u i*star (u j))*inner ℂ (ket i) (T (ket j)) := by
  rw [ket_inner,fock_unitary_channel_apply,fock_phase_unitary_apply,
    fock_phase_symm_ket,map_smul]
  simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,ket_inner]
  ring

/-- For a diagonal unitary even the raw trace selector is unchanged, because
every diagonal coefficient is unchanged; density-domain claims remain typed. -/
theorem fock_phase_channel_trace {ι : Type*} [DecidableEq ι]
    (u : ι → ℂ) (hu : ∀ i,‖u i‖=1) (T : FockOperator ι) :
    fockTrace (fockUnitaryChannel (fockPhaseUnitary u hu) T)=fockTrace T := by
  apply tsum_congr
  intro i
  rw [fock_phase_channel_coefficient,mul_comm (u i) (star (u i)),unit_modulus_star_mul (hu i),one_mul]

/-- A genuine local system operation on any reference Hilbert index set. -/
def localPhaseUnitary {ι κ : Type*} (u : ι → ℂ) (hu : ∀ i,‖u i‖=1) :
    FockSpace (ι × κ) ≃ₗᵢ[ℂ] FockSpace (ι × κ) :=
  fockPhaseUnitary (fun p=>u p.1) (fun p=>hu p.1)

/-- The tensor extension is CONSTRUCTED for every reference, not assumed.
The coefficient formula fixes its identity action on reference matrix units. -/
theorem local_phase_tensor_coefficients {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (u : ι → ℂ) (hu : ∀ i,‖u i‖=1) (T : FockOperator (ι × κ)) (i j : ι) (k l : κ) :
    inner ℂ (ket (i,k)) (fockUnitaryChannel (localPhaseUnitary u hu) T (ket (j,l)))=
      (u i*star (u j))*inner ℂ (ket (i,k)) (T (ket (j,l))) :=
  fock_phase_channel_coefficient _ _ T (i,k) (j,l)

/-- Local unitary conjugation transports the domain-specific reference PT
relation without assuming a globally bounded partial-transpose map. -/
theorem local_phase_partial_transpose {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (u : ι → ℂ) (hu : ∀ i,‖u i‖=1) (T S : FockOperator (ι × κ))
    (hPT : HasReferencePartialTranspose T S) :
    HasReferencePartialTranspose (fockUnitaryChannel (localPhaseUnitary u hu) T)
      (fockUnitaryChannel (localPhaseUnitary u hu) S) := by
  intro i j k l
  rw [local_phase_tensor_coefficients,local_phase_tensor_coefficients,hPT i j k l]

/-- Number-phase rotation with an actual infinite-dimensional unitary. -/
def numberPhaseUnitary {κ : Type*} (z : ℂ) (hz : ‖z‖=1) :
    FockSpace (ℕ × κ) ≃ₗᵢ[ℂ] FockSpace (ℕ × κ) :=
  localPhaseUnitary (fun k=>z^k) (by intro k;rw [norm_pow,hz,one_pow])

/-- Every input density and every reference type are retained. -/
theorem local_phase_all_reference_density {ι κ : Type*}
    (u : ι → ℂ) (hu : ∀ i,‖u i‖=1) (rho : FockDensity (ι × κ)) :
    0≤(fockUnitaryDensity (localPhaseUnitary u hu) rho).operator ∧
    IsFockTraceClass (fockUnitaryDensity (localPhaseUnitary u hu) rho).operator ∧
    fockTrace (fockUnitaryDensity (localPhaseUnitary u hu) rho).operator=1 :=
  ⟨(fockUnitaryDensity (localPhaseUnitary u hu) rho).positive,
    (fockUnitaryDensity (localPhaseUnitary u hu) rho).traceClass,
    (fockUnitaryDensity (localPhaseUnitary u hu) rho).trace_one⟩

end Inflation.Bosonic

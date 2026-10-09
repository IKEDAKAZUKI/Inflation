import Inflation.Bosonic.SeparableMixtures

/-! Continuous coherent measurement followed by unit-vector preparation is a
constructed entanglement-breaking channel on every reference type. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open MeasureTheory InnerProductSpace Filter Topology FockTraceClass
open scoped ENNReal ComplexOrder

def coherentReferenceVector {κ : Type*} (p : ℝ × ℝ) (x : FockSpace (ℕ × κ)) :
    FockSpace κ :=
  (Real.sqrt Real.pi : ℂ)⁻¹ •
    (fockLeftEmbed (normalizedCoherent (planeAmplitude p))).adjoint x

theorem coherent_amplified_kraus {κ : Type*} (out : ℝ × ℝ → FockSpace ℕ)
    (p : ℝ × ℝ) (x : FockSpace (ℕ × κ)) :
    fockAmplifyOperator (coherentKraus out p) x =
      fockProduct (out p) (coherentReferenceVector p x) := by
  have he : fockAmplifyOperator (κ:=κ) (coherentKraus out p) =
      (fockLeftEmbed (out p)).comp
        ((Real.sqrt Real.pi : ℂ)⁻¹ • (fockLeftEmbed (normalizedCoherent (planeAmplitude p))).adjoint) := by
    apply operator_ext_ket
    rintro ⟨i,r⟩
    rw [← fock_product_kets i r,fock_amplify_product,coherent_kraus_apply]
    rw [fock_product_kets]
    simp only [ContinuousLinearMap.comp_apply,smul_apply,left_embed_adjoint_ket,
      map_smul,fock_left_embed_apply,smul_smul]
    change fockProduct (((Real.sqrt Real.pi : ℂ)⁻¹ *
      inner ℂ (normalizedCoherent (planeAmplitude p)) (ket i)) • out p) (ket r) = _
    rw [fock_product_smul_left,← inner_conj_symm,ket_inner]
    rfl
  exact congrArg (fun L : FockOperator (ℕ × κ) => L x) he

def coherentMeasurePrepare (out : ℝ × ℝ → FockSpace ℕ) (hout : Continuous out)
    (hn : ∀ p, ‖out p‖=1) : FockChannel ℕ ℕ :=
  planeFrameChannel (coherentPlaneFrame out hout hn)

theorem coherent_measure_prepare_all_input_integral
    (out : ℝ × ℝ → FockSpace ℕ) (hout : Continuous out) (hn : ∀ p, ‖out p‖=1)
    (T : FockTraceClass ℕ) :
    Integrable (fun p : ℝ × ℝ => sandwich (coherentKraus out p) (coherentKraus out p).adjoint T) ∧
      (coherentMeasurePrepare out hout hn).map T =
        ∫ p : ℝ × ℝ, sandwich (coherentKraus out p) (coherentKraus out p).adjoint T :=
  ⟨(plane_frame_integrable_bound (coherentPlaneFrame out hout hn) T).1,rfl⟩

theorem coherent_measure_prepare_entanglement_breaking
    (out : ℝ × ℝ → FockSpace ℕ) (hout : Continuous out) (hn : ∀ p, ‖out p‖=1) :
    (coherentMeasurePrepare out hout hn).IsEntanglementBreaking := by
  intro κ T hT
  apply density_image_mem_of_pure
    ((coherentMeasurePrepare out hout hn).tensor κ) separable_convex separable_isClosed _ T hT
  intro S hS
  obtain ⟨x,hx,rfl⟩ := hS
  let A := amplifiedPlaneFrame (coherentPlaneFrame out hout hn) κ
  change IsSeparable (planeFrameMap A (rankOneOp x x))
  rw [plane_frame_map_rank_one]
  apply closed_convex_normalized_integral {T : FockTraceClass (ℕ × κ) | IsSeparable T}
    separable_convex separable_isClosed _ (plane_frame_rank_one_continuous A x x)
    (plane_frame_rank_one_integrable A x x)
  · simpa only [rankOneOp_norm,← pow_two,hx,one_pow] using A.normalized x
  · intro p hp
    have he : A.op p x = fockProduct (out p) (coherentReferenceVector p x) :=
      coherent_amplified_kraus out p x
    have hv : coherentReferenceVector p x ≠ 0 := by
      intro hz
      apply hp
      have hzero : fockProduct (out p) (0 : FockSpace κ)=0 :=
        norm_eq_zero.mp (by simp only [fock_product_norm,norm_zero,mul_zero])
      rw [he,hz,hzero,rankOneOp_zero_left]
    rw [he]
    exact normalized_product_dyad_separable (out p) (coherentReferenceVector p x) (hn p) hv

end Inflation.Bosonic

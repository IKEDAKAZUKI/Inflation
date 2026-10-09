import Inflation.Bosonic.FiniteFockCompression
import Inflation.Bosonic.WeylTranspose
import Inflation.Bosonic.GaussianWeylAction

/-! Partial transpose on two separately trace-class original operators.
The finite matrix identity passes to two separate trace-norm limits. The
argument does not assume continuity of partial transpose on all trace class. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open InnerProductSpace FockTraceClass Filter Topology

lemma bounded_pairing_rank_one {ι : Type*} (A : FockOperator ι) (u v : FockSpace ι) :
    boundedPairing A (rankOneOp u v)=inner ℂ v (A u) := by
  simp only [boundedPairing,ContinuousLinearMap.comp_apply,sandwich_rankOne,
    ContinuousLinearMap.adjoint_one,ContinuousLinearMap.one_apply,rankOneOp_trace]

lemma finite_compressed_pairing {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (T : FockTraceClass ι) (A : FockOperator ι) :
    boundedPairing A (fockFiniteCompression s T) =
      ∑ i ∈ s, ∑ j ∈ s, (T.val (ket j) i) * inner ℂ (ket j) (A (ket i)) := by
  rw [fock_finite_compression_expansion]
  simp only [map_sum,map_smul,smul_eq_mul,bounded_pairing_rank_one]

lemma finite_tensor_matrix_coefficient (A B : FockOperator ℕ) (p q : ℕ × ℕ) :
    inner ℂ (ket q) (fockTensorOperator A B (ket p)) =
      inner ℂ (ket q.1) (A (ket p.1)) * inner ℂ (ket q.2) (B (ket p.2)) := by
  rw [← fock_product_kets p.1 p.2,← fock_product_kets q.1 q.2,fock_tensor_product,fock_product_inner]

lemma finite_quad_reference_swap (s : Finset ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ i ∈ s, ∑ k ∈ s, ∑ j ∈ s, ∑ l ∈ s, f i j k l) =
      ∑ i ∈ s, ∑ k ∈ s, ∑ j ∈ s, ∑ l ∈ s, f i j l k := by
  apply Finset.sum_congr rfl
  intro i hi
  calc
    _ = ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ s, f i j k l := Finset.sum_comm
    _ = ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ s, f i j l k := by
      apply Finset.sum_congr rfl
      intro j hj
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The original matrix PT relation gives the finite tensor-observable identity. -/
theorem finite_reference_pt_pairing (rho T : FockTraceClass (ℕ × ℕ))
    (hPT : HasReferencePartialTranspose rho.val T.val) (s : Finset ℕ) (A B : FockOperator ℕ) :
    boundedPairing (fockTensorOperator A B) (fockFiniteCompression (s ×ˢ s) T) =
      boundedPairing (fockTensorOperator A (fockTranspose B)) (fockFiniteCompression (s ×ˢ s) rho) := by
  have hc (i j k l : ℕ) : T.val (ket (j,l)) (i,k)=rho.val (ket (j,k)) (i,l) := by
    simpa only [ket_inner] using hPT i j k l
  simp only [finite_compressed_pairing,finite_tensor_matrix_coefficient,Finset.sum_product]
  simp only [ket_inner,fock_transpose_coordinate,hc]
  exact finite_quad_reference_swap s
    (fun i j k l => rho.val (ket (j,k)) (i,l) * (A (ket i) j * B (ket k) l))

/-- Both bounded-observable limits use the actual original trace norm.
Positivity, Gaussianity and moment-domain hypotheses are unnecessary. -/
theorem reference_pt_tensor_pairing (rho T : FockTraceClass (ℕ × ℕ))
    (hPT : HasReferencePartialTranspose rho.val T.val) (A B : FockOperator ℕ) :
    boundedPairing (fockTensorOperator A B) T =
      boundedPairing (fockTensorOperator A (fockTranspose B)) rho := by
  have hleft := ((boundedPairing (fockTensorOperator A B)).continuous.tendsto T).comp
    (fock_square_compression_tendsto T)
  have hright := ((boundedPairing (fockTensorOperator A (fockTranspose B))).continuous.tendsto rho).comp
    (fock_square_compression_tendsto rho)
  have he (s : Finset ℕ) := finite_reference_pt_pairing rho T hPT s A B
  simp only [Function.comp_def,he] at hleft
  exact tendsto_nhds_unique hleft hright

/-- Transposition of the same actual trace-class operator reverses precisely
the reference momentum in its full bounded Weyl characteristic. -/
theorem reference_pt_joint_weyl_characteristic (rho T : FockTraceClass (ℕ × ℕ))
    (hPT : HasReferencePartialTranspose rho.val T.val) (xi zeta : WeylSpace) :
    jointWeylCharacteristic T xi zeta =
      jointWeylCharacteristic rho xi (referenceTransposeParameter zeta) := by
  change boundedPairing (fockTensorOperator (weyl xi) (weyl zeta)) T = _
  rw [reference_pt_tensor_pairing rho T hPT,original_weyl_transpose]
  rfl

/-- The channel's already-constructed source PT, not a separately declared Gaussian. -/
theorem actual_source_output_pt_characteristic (C : FockChannel ℕ ℕ) (n : ℝ) (hn : 0 < n)
    (xi zeta : WeylSpace) :
    jointWeylCharacteristic (C.sourceTMSVOutputPT n hn) xi zeta =
      jointWeylCharacteristic (C.sourceTMSVOutput n hn) xi (referenceTransposeParameter zeta) :=
  reference_pt_joint_weyl_characteristic _ _ (C.source_tmsv_output_pt_domain n hn).2.1 xi zeta

/-- Literal all-rank actual-output PT characteristic from the original X,Y law.
No covariance or original-output finite-energy assumption is used. -/
theorem actual_gaussian_source_pt_characteristic (C : FockChannel ℕ ℕ) (X Y : OnePhaseMatrix)
    (hC : ActualGaussianWeylLaw C X Y) (n : ℝ) (hn : 0 < n) (xi zeta : WeylSpace) :
    jointWeylCharacteristic (C.sourceTMSVOutputPT n hn) xi zeta =
      Complex.exp ((-oneCovarianceForm Y xi/2 : ℝ):ℂ) *
        Complex.exp (tmsvDisplacementExponent (tmsvParameter n)
          (weylAmplitude (oneWeylPullback X xi))
          (weylAmplitude (referenceTransposeParameter zeta))) := by
  rw [actual_source_output_pt_characteristic]
  rw [C.source_tmsv_joint_weyl_action (oneWeylPullback X)
    (fun xi => Complex.exp ((-oneCovarianceForm Y xi/2 : ℝ):ℂ)) hC n hn]
  rw [joint_weyl_characteristic_trace]
  congr 1
  exact source_tmsv_joint_characteristic n hn _ _

end Inflation.Bosonic

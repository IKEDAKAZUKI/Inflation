import Mukanov.Bosonic.PlaneFrames

/-! Full-plane Kraus analysis preserves the Hilbert inner product on every
input. The normalization comes from the proved square-integral identity. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov.Bosonic
open MeasureTheory InnerProductSpace Filter Topology
open scoped ENNReal

def planeFrameL2 {ι μ : Type*} (A : PlaneFrame ι μ) (x : FockSpace ι) :
    Lp (FockSpace μ) 2 (volume : Measure (ℝ × ℝ)) :=
  (A.memLp x).toLp (fun p => A.op p x)

lemma plane_frame_L2_ae {ι μ : Type*} (A : PlaneFrame ι μ) (x : FockSpace ι) :
    (planeFrameL2 A x : ℝ × ℝ → FockSpace μ) =ᵐ[volume] fun p => A.op p x :=
  (A.memLp x).coeFn_toLp

lemma plane_frame_L2_norm {ι μ : Type*} (A : PlaneFrame ι μ) (x : FockSpace ι) :
    ‖planeFrameL2 A x‖=‖x‖ := by
  have he : inner ℂ (planeFrameL2 A x) (planeFrameL2 A x) = ((‖x‖^2:ℝ):ℂ) := by
    rw [MeasureTheory.L2.inner_def]
    calc
      _ = ∫ p : ℝ × ℝ, ((‖A.op p x‖^2:ℝ):ℂ) := by
        apply integral_congr_ae
        filter_upwards [plane_frame_L2_ae A x] with p hp
        rw [hp, fock_inner_self]
      _ = _ := by
        have hi := Complex.ofRealCLM.integral_comp_comm
          ((memLp_two_iff_integrable_sq_norm (A.memLp x).1).mp (A.memLp x))
        change (∫ p : ℝ × ℝ, ((‖A.op p x‖^2:ℝ):ℂ)) =
          ((∫ p : ℝ × ℝ, ‖A.op p x‖^2 : ℝ):ℂ) at hi
        rw [hi,A.normalized]
  have hn := congrArg Complex.re he
  simp [inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow] at hn
  nlinarith [norm_nonneg (planeFrameL2 A x),norm_nonneg x]

/-- An actual linear isometry into the outcome L2 space. -/
def planeFrameAnalysis {ι μ : Type*} (A : PlaneFrame ι μ) :
    FockSpace ι →ₗᵢ[ℂ] Lp (FockSpace μ) 2 (volume : Measure (ℝ × ℝ)) where
  toFun := planeFrameL2 A
  map_add' := by
    intro x y
    apply Lp.ext
    filter_upwards [plane_frame_L2_ae A (x+y),plane_frame_L2_ae A x,
      plane_frame_L2_ae A y,Lp.coeFn_add (planeFrameL2 A x) (planeFrameL2 A y)] with p h h1 h2 h3
    simp only [Pi.add_apply] at h3
    rw [h,h3,h1,h2,map_add]
  map_smul' := by
    intro c x
    change planeFrameL2 A (c • x) = c • planeFrameL2 A x
    apply Lp.ext
    filter_upwards [plane_frame_L2_ae A (c • x),plane_frame_L2_ae A x,
      Lp.coeFn_smul c (planeFrameL2 A x)] with p h h1 h2
    simp only [Pi.smul_apply] at h2
    rw [h,h2,h1,map_smul]
  norm_map' := plane_frame_L2_norm A

/-- Polarization is retained for off-diagonal complex trace-class inputs. -/
theorem plane_frame_inner_integral {ι μ : Type*} (A : PlaneFrame ι μ)
    (x y : FockSpace ι) :
    (∫ p : ℝ × ℝ, inner ℂ (A.op p x) (A.op p y))=inner ℂ x y := by
  have h := (planeFrameAnalysis A).inner_map_map x y
  change inner ℂ (planeFrameL2 A x) (planeFrameL2 A y)=inner ℂ x y at h
  rw [MeasureTheory.L2.inner_def] at h
  refine (integral_congr_ae ?_).trans h
  filter_upwards [plane_frame_L2_ae A x,plane_frame_L2_ae A y] with p hx hy
  rw [hx,hy]

end Mukanov.Bosonic

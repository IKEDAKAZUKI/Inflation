import Inflation.Bosonic.PositiveDecomposition

/-! Actual pure-factor embeddings and mixed product states. Separability of
an arbitrary mixed factor follows from the CFC positive trace-norm series. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

def fockRightEmbed {ι κ : Type*} (y : FockSpace κ) : FockSpace ι →L[ℂ] FockSpace (ι × κ) :=
  ({toFun := fun x=>fockProduct x y,
    map_add' := by intro x z; apply lp.ext; funext p; change (x p.1+z p.1)*y p.2=x p.1*y p.2+z p.1*y p.2; ring,
    map_smul' := by intro c x; exact fock_product_smul_left c x y} :
      FockSpace ι →ₗ[ℂ] FockSpace (ι × κ)).mkContinuous ‖y‖ (by
        intro x; change ‖fockProduct x y‖≤‖y‖*‖x‖; rw [fock_product_norm,mul_comm])

def fockLeftEmbed {ι κ : Type*} (x : FockSpace ι) : FockSpace κ →L[ℂ] FockSpace (ι × κ) :=
  ({toFun := fun y=>fockProduct x y,
    map_add' := by intro y z; apply lp.ext; funext p; change x p.1*(y p.2+z p.2)=x p.1*y p.2+x p.1*z p.2; ring,
    map_smul' := by intro c y; exact fock_product_smul_right c x y} :
      FockSpace κ →ₗ[ℂ] FockSpace (ι × κ)).mkContinuous ‖x‖ (by
        intro y; change ‖fockProduct x y‖≤‖x‖*‖y‖; rw [fock_product_norm])

@[simp] lemma fock_right_embed_apply {ι κ : Type*} (y : FockSpace κ) (x : FockSpace ι) :
    fockRightEmbed y x=fockProduct x y := rfl
@[simp] lemma fock_left_embed_apply {ι κ : Type*} (x : FockSpace ι) (y : FockSpace κ) :
    fockLeftEmbed x y=fockProduct x y := rfl

def fockRightIsometry {ι κ : Type*} (y : FockSpace κ) (hy : ‖y‖=1) :
    FockSpace ι →ₗᵢ[ℂ] FockSpace (ι × κ) where
  toLinearMap := (fockRightEmbed y).toLinearMap
  norm_map' := by intro x; simp [hy]

def fockLeftIsometry {ι κ : Type*} (x : FockSpace ι) (hx : ‖x‖=1) :
    FockSpace κ →ₗᵢ[ℂ] FockSpace (ι × κ) where
  toLinearMap := (fockLeftEmbed x).toLinearMap
  norm_map' := by intro y; simp [hx]

@[simp] lemma right_isometry_apply {ι κ : Type*} (y : FockSpace κ) (hy : ‖y‖=1) (x : FockSpace ι) :
    fockRightIsometry y hy x=fockProduct x y := rfl
@[simp] lemma left_isometry_apply {ι κ : Type*} (x : FockSpace ι) (hx : ‖x‖=1) (y : FockSpace κ) :
    fockLeftIsometry x hx y=fockProduct x y := rfl

@[simp] lemma right_embed_adjoint_ket {ι κ : Type*} (y : FockSpace κ) (i : ι) (r : κ) :
    (fockRightEmbed y).adjoint (ket (i,r))=star (y r) • ket i := by
  apply ext_inner_right ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left,ket_inner,inner_smul_left,ket_inner]
  simp only [fock_right_embed_apply,fock_product_apply]
  change x i*y r=star (star (y r))*x i
  rw [star_star]
  ring

@[simp] lemma left_embed_adjoint_ket {ι κ : Type*} (x : FockSpace ι) (i : ι) (r : κ) :
    (fockLeftEmbed x).adjoint (ket (i,r))=star (x i) • ket r := by
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left,ket_inner,inner_smul_left,ket_inner]
  simp only [fock_left_embed_apply,fock_product_apply]
  change x i*y r=star (star (x i))*y r
  rw [star_star]

@[simp] lemma fock_product_kets {ι κ : Type*} (i : ι) (r : κ) :
    fockProduct (ket i) (ket r)=ket (i,r) := by
  classical
  apply lp.ext
  funext p
  rcases p with ⟨j,s⟩
  simp only [fock_product_apply,ket_apply,Prod.mk.injEq]
  by_cases hi : i=j <;> by_cases hr : r=s <;> simp [hi,hr]

namespace FockTraceClass

/-- Insert a pure reference factor into an arbitrary local trace-class input. -/
def rightProduct {ι κ : Type*} (y : FockSpace κ) :
    FockTraceClass ι →L[ℂ] FockTraceClass (ι × κ) :=
  sandwich (fockRightEmbed y) (fockRightEmbed y).adjoint

/-- Insert a pure system factor into an arbitrary reference trace-class input. -/
def leftProduct {ι κ : Type*} (x : FockSpace ι) :
    FockTraceClass κ →L[ℂ] FockTraceClass (ι × κ) :=
  sandwich (fockLeftEmbed x) (fockLeftEmbed x).adjoint

@[simp] lemma right_product_rankOne {ι κ : Type*} (y : FockSpace κ) (u v : FockSpace ι) :
    rightProduct y (rankOneOp u v)=rankOneOp (fockProduct u y) (fockProduct v y) := by
  simp only [rightProduct,sandwich_rankOne,ContinuousLinearMap.adjoint_adjoint,fock_right_embed_apply]

@[simp] lemma left_product_rankOne {ι κ : Type*} (x : FockSpace ι) (u v : FockSpace κ) :
    leftProduct x (rankOneOp u v)=rankOneOp (fockProduct x u) (fockProduct x v) := by
  simp only [leftProduct,sandwich_rankOne,ContinuousLinearMap.adjoint_adjoint,fock_left_embed_apply]

lemma right_product_trace {ι κ : Type*} (y : FockSpace κ) (hy : ‖y‖=1) (T : FockTraceClass ι) :
    trace (rightProduct y T)=trace T := isometryPush_trace (fockRightIsometry y hy) T

lemma left_product_trace {ι κ : Type*} (x : FockSpace ι) (hx : ‖x‖=1) (T : FockTraceClass κ) :
    trace (leftProduct x T)=trace T := isometryPush_trace (fockLeftIsometry x hx) T

lemma right_product_coefficient {ι κ : Type*} (y : FockSpace κ) (T : FockTraceClass ι)
    (a b : ι) (r s : κ) :
    inner ℂ (ket (a,r)) ((rightProduct y T).val (ket (b,s)))=
      (star (y s)*y r)*inner ℂ (ket a) (T.val (ket b)) := by
  change inner ℂ (ket (a,r)) (fockRightEmbed y (T.val ((fockRightEmbed y).adjoint (ket (b,s)))))=_
  rw [right_embed_adjoint_ket,map_smul,map_smul,inner_smul_right]
  simp only [ket_inner,fock_right_embed_apply,fock_product_apply]
  ring

lemma left_product_coefficient {ι κ : Type*} (x : FockSpace ι) (T : FockTraceClass κ)
    (a b : ι) (r s : κ) :
    inner ℂ (ket (a,r)) ((leftProduct x T).val (ket (b,s)))=
      (star (x b)*x a)*inner ℂ (ket r) (T.val (ket s)) := by
  change inner ℂ (ket (a,r)) (fockLeftEmbed x (T.val ((fockLeftEmbed x).adjoint (ket (b,s)))))=_
  rw [left_embed_adjoint_ket,map_smul,map_smul,inner_smul_right]
  simp only [ket_inner,fock_left_embed_apply,fock_product_apply]
  ring

/-- Extension from pure states to all density inputs by trace-norm continuity. -/
theorem density_image_mem_of_pure {ι μ : Type*}
    (Phi : FockTraceClass ι →L[ℂ] FockTraceClass μ) {C : Set (FockTraceClass μ)}
    (hc : Convex ℝ C) (hclosed : IsClosed C)
    (hpure : ∀ T ∈ pureStates ι, Phi T ∈ C)
    (T : FockTraceClass ι) (hT : IsDensity T) : Phi T ∈ C := by
  have hcv : Convex ℝ {S : FockTraceClass ι | Phi S ∈ C} := by
    intro A hA B hB a b ha hb hab
    simp only [Set.mem_ofPred_eq,real_smul_eq,map_add,map_smul]
    exact hc hA hB ha hb hab
  exact closedConvexHull_min hpure hcv (hclosed.preimage Phi.continuous)
    (density_mem_closedConvexHull_pure T hT)

/-- An arbitrary mixed local density tensor a pure reference is separable. -/
theorem right_product_density_separable {ι κ : Type*} (y : FockSpace κ) (hy : ‖y‖=1)
    (T : FockTraceClass ι) (hT : IsDensity T) : IsSeparable (rightProduct y T) := by
  apply density_image_mem_of_pure (rightProduct y) separable_convex separable_isClosed _ T hT
  intro S hS
  obtain ⟨x,hx,rfl⟩ := hS
  rw [right_product_rankOne]
  exact product_pure_isSeparable x y hx hy

/-- A reset with an arbitrary mixed reference marginal is separable. -/
theorem left_product_density_separable {ι κ : Type*} (x : FockSpace ι) (hx : ‖x‖=1)
    (T : FockTraceClass κ) (hT : IsDensity T) : IsSeparable (leftProduct x T) := by
  apply density_image_mem_of_pure (leftProduct x) separable_convex separable_isClosed _ T hT
  intro S hS
  obtain ⟨y,hy,rfl⟩ := hS
  rw [left_product_rankOne]
  exact product_pure_isSeparable x y hx hy

end FockTraceClass
end Inflation.Bosonic

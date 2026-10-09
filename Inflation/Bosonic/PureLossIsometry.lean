import Inflation.Bosonic.TraceDomain
import Mathlib.Data.Nat.Choose.Sum

/-! The actual infinite-dimensional pure-loss Stinespring isometry, with
arbitrary reference index type. Binomial normalization is proved before
constructing the Hilbert-space map, including both endpoints eta=0,1. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal CStarAlgebra NonUnitalContinuousFunctionalCalculus

lemma fock_square_hasSum {ι : Type*} (x : FockSpace ι) :
    HasSum (fun i=>‖x i‖^2) (‖x‖^2) := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
    lp.hasSum_norm (by norm_num : 0<(2:ℝ≥0∞).toReal) x

/-- Binomial loss amplitude; the square-root form retains nonnegative phases. -/
def pureLossWeight (eta : ℝ) (m ell : ℕ) : ℝ :=
  Real.sqrt ((m.choose ell : ℝ)*eta^(m-ell)*(1-eta)^ell)

lemma pure_loss_weight_nonneg (eta : ℝ) (m ell : ℕ) : 0≤pureLossWeight eta m ell :=
  Real.sqrt_nonneg _

lemma pure_loss_weight_square {eta : ℝ} (h0 : 0≤eta) (h1 : eta≤1) (m ell : ℕ) :
    pureLossWeight eta m ell^2=(m.choose ell : ℝ)*eta^(m-ell)*(1-eta)^ell := by
  apply Real.sq_sqrt
  positivity

lemma pure_loss_weight_sum {eta : ℝ} (h0 : 0≤eta) (h1 : eta≤1) (m : ℕ) :
    (∑ ell∈Finset.range (m+1),pureLossWeight eta m ell^2)=1 := by
  simp only [pure_loss_weight_square h0 h1]
  calc
    _ = ((1-eta)+eta)^m := by
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro ell hell
      ring
    _ = 1 := by simp

lemma pure_loss_weight_sum_fin {eta : ℝ} (h0 : 0≤eta) (h1 : eta≤1) (m : ℕ) :
    (∑ ell : Fin (m+1),pureLossWeight eta m ell^2)=1 := by
  have h := Fin.sum_univ_eq_sum_range (fun ell : ℕ=>pureLossWeight eta m ell^2) (m+1)
  exact h.trans (pure_loss_weight_sum h0 h1 m)

/-- Reindex output photon numbers by input total number and lost photons. -/
def pureLossIndexEquiv (κ : Type*) : ((ℕ × κ) × ℕ) ≃ (Σ p : ℕ × κ,Fin (p.1+1)) where
  toFun p := ⟨(p.1.1+p.2,p.1.2),⟨p.2,by omega⟩⟩
  invFun p := ((p.1.1-p.2,p.1.2),p.2)
  left_inv := by
    rintro ⟨⟨a,r⟩,l⟩
    simp
  right_inv := by
    rintro ⟨⟨m,r⟩,⟨ell,hell⟩⟩
    have hle : ell≤m := by omega
    simp [Nat.sub_add_cancel hle]
    apply (Fin.heq_ext_iff (by omega)).mpr
    rfl

/-- The extended sum is evaluated before finite l2 membership is inferred. -/
lemma pure_loss_extended_norm {κ : Type*} {eta : ℝ} (h0 : 0≤eta) (h1 : eta≤1)
    (x : FockSpace (ℕ × κ)) :
    (∑' p : (ℕ × κ) × ℕ,ENNReal.ofReal
      (‖(pureLossWeight eta (p.1.1+p.2) p.2 : ℂ)*x (p.1.1+p.2,p.1.2)‖^2))=
      ENNReal.ofReal (‖x‖^2) := by
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (pure_loss_weight_nonneg _ _ _),mul_pow]
  let f : (Σ p : ℕ × κ,Fin (p.1+1)) → ℝ≥0∞ := fun p=>
    ENNReal.ofReal (pureLossWeight eta p.1.1 p.2^2*‖x p.1‖^2)
  change (∑' p,f (pureLossIndexEquiv κ p))=ENNReal.ofReal (‖x‖^2)
  rw [(pureLossIndexEquiv κ).tsum_eq f,ENNReal.tsum_sigma']
  have he : ∀ p : ℕ × κ,(∑' ell : Fin (p.1+1),f ⟨p,ell⟩)=ENNReal.ofReal (‖x p‖^2) := by
    intro p
    change (∑' ell : Fin (p.1+1),ENNReal.ofReal
      (pureLossWeight eta p.1 ell^2*‖x p‖^2))=ENNReal.ofReal (‖x p‖^2)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun ell=>mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (hasSum_fintype _).summable,tsum_fintype,← Finset.sum_mul,pure_loss_weight_sum_fin h0 h1,one_mul]
  rw [tsum_congr he,← ENNReal.ofReal_tsum_of_nonneg (fun p=>sq_nonneg _) (fock_square_hasSum x).summable,
    (fock_square_hasSum x).tsum_eq]

lemma pure_loss_square_summable {κ : Type*} {eta : ℝ} (h0 : 0≤eta) (h1 : eta≤1)
    (x : FockSpace (ℕ × κ)) :
    Summable (fun p : (ℕ × κ) × ℕ=>
      ‖(pureLossWeight eta (p.1.1+p.2) p.2 : ℂ)*x (p.1.1+p.2,p.1.2)‖^2) := by
  apply (nonnegative_tsum_finite_iff _ (fun p=>sq_nonneg _)).mp
  rw [pure_loss_extended_norm h0 h1 x]
  exact ENNReal.ofReal_ne_top

def pureLossVector {κ : Type*} (eta : ℝ) (h0 : 0≤eta) (h1 : eta≤1)
    (x : FockSpace (ℕ × κ)) : FockSpace ((ℕ × κ) × ℕ) :=
  ⟨fun p=>(pureLossWeight eta (p.1.1+p.2) p.2 : ℂ)*x (p.1.1+p.2,p.1.2),
    memℓp_gen (by simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using pure_loss_square_summable h0 h1 x)⟩

lemma pure_loss_vector_norm {κ : Type*} {eta : ℝ} (h0 : 0≤eta) (h1 : eta≤1)
    (x : FockSpace (ℕ × κ)) : ‖pureLossVector eta h0 h1 x‖=‖x‖ := by
  have he := pure_loss_extended_norm h0 h1 x
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun p=>sq_nonneg _) (pure_loss_square_summable h0 h1 x)] at he
  have hh := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_ofReal (tsum_nonneg (fun p=>sq_nonneg _)),ENNReal.toReal_ofReal (sq_nonneg _)] at hh
  have hn := (fock_square_hasSum (pureLossVector eta h0 h1 x)).tsum_eq
  change (∑' p,‖(pureLossVector eta h0 h1 x) p‖^2)=‖x‖^2 at hh
  rw [hn] at hh
  nlinarith [norm_nonneg (pureLossVector eta h0 h1 x),norm_nonneg x]

/-- No finite cutoff and no Gaussian-output existence field: this is an
actual linear isometry on the full Hilbert space for every reference κ. -/
def pureLossIsometry {κ : Type*} (eta : ℝ) (h0 : 0≤eta) (h1 : eta≤1) :
    FockSpace (ℕ × κ) →ₗᵢ[ℂ] FockSpace ((ℕ × κ) × ℕ) where
  toFun := pureLossVector eta h0 h1
  map_add' x y := by
    apply lp.ext;funext p
    change _=pureLossVector eta h0 h1 x p+pureLossVector eta h0 h1 y p
    simp only [pureLossVector,lp.coeFn_add,Pi.add_apply,mul_add]
  map_smul' z x := by
    apply lp.ext;funext p
    simp only [pureLossVector,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring
  norm_map' := pure_loss_vector_norm h0 h1

@[simp] theorem pure_loss_isometry_apply {κ : Type*} (eta : ℝ) (h0 : 0≤eta) (h1 : eta≤1)
    (x : FockSpace (ℕ × κ)) (a ell : ℕ) (r : κ) :
    pureLossIsometry eta h0 h1 x ((a,r),ell)=
      (pureLossWeight eta (a+ell) ell : ℂ)*x (a+ell,r) := rfl

end Inflation.Bosonic

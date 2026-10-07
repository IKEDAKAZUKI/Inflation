import Mukanov.Analysis.L1Hamiltonian

/-! The original finite-surface Hamiltonian initial-value problem at locally
L1 regularity. The coefficient, initial surface, and identity initial value
construct the solution on the whole positive half-line. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov
open MeasureTheory Set Filter Topology
open scoped Matrix.Norms.L2Operator

/-- Finite initial-value existence and uniqueness without an ultraviolet
normalization, resonant limit, supplied fundamental matrix, or continuity input. -/
theorem hamiltonian_L1_initial_value {K : ℝ → Mat4} {a : ℝ}
    (ha : 0<a) (hKloc : ∀ b>0,∀ c>0,IntervalIntegrable K volume b c)
    (hK : ∀ᵐ t,0<t → (K t).transpose*omega4+omega4*K t=0) :
    ∃ F : ℝ → Mat4, F a=1 ∧ LocallyACMatrixOnIoi F 0 ∧
      (∀ᵐ t,0<t → HasDerivAt F (K t*F t) t) ∧
      (∀ t>0,IsPaperSymplectic (F t)) ∧
      (∀ G : ℝ → Mat4, G a=1 → LocallyACMatrixOnIoi G 0 →
        (∀ᵐ t,0<t → HasDerivAt G (K t*G t) t) → ∀ t>0,G t=F t) := by
  classical
  obtain ⟨n0,hn0⟩ := acPatch_cover (a := a) ha
  let D := fun n => acPatchDomain a (max n0 n)
  have hDa (n : ℕ) : a ∈ D n := acPatch_monotone a (le_max_left n0 n) hn0
  have hDpos {n : ℕ} {t : ℝ} (ht : t ∈ D n) : 0<t := acPatch_mem_pos ht
  have hDcover (t : ℝ) (ht : 0<t) : ∃ n : ℕ,t ∈ D n := by
    obtain ⟨n,hn⟩ := acPatch_cover (a := a) ht
    exact ⟨n,acPatch_monotone a (le_max_right n0 n) hn⟩
  have hDinterval {x y : ℝ} (hx : 0<x) (hy : 0<y) : ∃ n : ℕ,uIcc x y ⊆ D n := by
    obtain ⟨n,hn⟩ := acPatch_interval (a := a) hx hy
    exact ⟨n,fun t ht => acPatch_monotone a (le_max_right n0 n) (hn ht)⟩
  let L := fun n => acPatchCoefficient K a (max n0 n)
  let hLi := fun n => acPatchCoefficient_integrable ha hKloc (max n0 n)
  let Z := fun n => volterraSeries (L n) (hLi n)
  let U := fun n t => Z n t*(Z n a)⁻¹
  have hZ (n : ℕ) (t : ℝ) : IsPaperSymplectic (Z n t) :=
    volterraSeries_hamiltonian_symplectic _ (hLi n)
      (acPatchCoefficient_hamiltonian a hK (max n0 n)) t
  have hZi (n : ℕ) : IsPaperSymplectic ((Z n a)⁻¹) := by
    change (Z n a)⁻¹*omega4*((Z n a)⁻¹).transpose=omega4
    calc
      _ = (Z n a)⁻¹*(Z n a*omega4*(Z n a).transpose)*((Z n a)⁻¹).transpose := by rw [hZ n a]
      _ = ((Z n a)⁻¹*Z n a)*omega4*((Z n a)⁻¹*Z n a).transpose := by
        rw [Matrix.transpose_mul]
        noncomm_ring
      _ = omega4 := by rw [paperSymplectic_inv_mul (hZ n a)]; simp
  have hU (n : ℕ) (t : ℝ) : IsPaperSymplectic (U n t) :=
    paperSymplectic_mul (hZ n t) (hZi n)
  have hUa (n : ℕ) : U n a=1 := paperSymplectic_mul_inv (hZ n a)
  have hUAC (n : ℕ) (x y : ℝ) : AbsolutelyContinuousOnInterval (U n) x y :=
    ac_matrix_mul ((volterraSeries_ac_and_ae (L n) (hLi n)).1 x y)
      (ac_constant ((Z n a)⁻¹) x y)
  have hUd (n : ℕ) : ∀ᵐ t,t ∈ D n → HasDerivAt (U n) (K t*U n t) t := by
    filter_upwards [(volterraSeries_ac_and_ae (L n) (hLi n)).2] with t ht
    intro htn
    have hm : t ∈ Icc (acPatchLower (max n0 n)) (acPatchUpper a (max n0 n)) := ⟨htn.1.le,htn.2.le⟩
    have hd := ht.mul_const ((Z n a)⁻¹)
    simpa only [U,Z,L,acPatchCoefficient,indicator_of_mem hm,mul_assoc] using hd
  have hseg (n : ℕ) {t : ℝ} (ht : t ∈ D n) : uIcc a t ⊆ D n := by
    intro u hu
    exact ⟨(lt_min (hDa n).1 ht.1).trans_le hu.1,
      hu.2.trans_lt (max_lt (hDa n).2 ht.2)⟩
  have hagree (n m : ℕ) {t : ℝ} (htn : t ∈ D n) (htm : t ∈ D m) : U n t=U m t := by
    apply ac_hamiltonian_initial_unique (hUAC n a t) (hUAC m a t)
      ((hUd n).mono (fun u hu hm => hu (hseg n htn hm)))
      ((hUd m).mono (fun u hu hm => hu (hseg m htm hm)))
      (hK.mono (fun u hu hm => hu (hDpos (hseg n htn hm)))) (hU n t)
    rw [hUa,hUa]
  let index := fun t (ht : 0<t) => Classical.choose (hDcover t ht)
  have hindex (t : ℝ) (ht : 0<t) : t ∈ D (index t ht) := Classical.choose_spec (hDcover t ht)
  let F := fun t => if ht : 0<t then U (index t ht) t else (1:Mat4)
  have hFU (n : ℕ) {t : ℝ} (htn : t ∈ D n) : F t=U n t := by
    have ht0 := hDpos htn
    rw [show F t=U (index t ht0) t from dif_pos ht0]
    exact hagree (index t ht0) n (hindex t ht0) htn
  have hFa : F a=1 := (hFU 0 (hDa 0)).trans (hUa 0)
  have hFAC : LocallyACMatrixOnIoi F 0 := by
    intro x y hx hy
    obtain ⟨n,hn⟩ := hDinterval hx hy
    exact ac_congr_on (hUAC n x y) (fun t ht => (hFU n (hn ht)).symm)
  have hFd : ∀ᵐ t,0<t → HasDerivAt F (K t*F t) t := by
    have hall : ∀ᵐ t,∀ n : ℕ,t ∈ D n → HasDerivAt (U n) (K t*U n t) t := ae_all_iff.mpr hUd
    filter_upwards [hall] with t ht
    intro ht0
    let n := index t ht0
    have htn := hindex t ht0
    rw [hFU n htn]
    apply (ht n htn).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds htn.1 htn.2] with u hu
    exact hFU n hu
  have hFs (t : ℝ) (ht : 0<t) : IsPaperSymplectic (F t) := by
    rw [hFU (index t ht) (hindex t ht)]
    exact hU _ t
  refine ⟨F,hFa,hFAC,hFd,hFs,?_⟩
  intro G hGa hGAC hGd t ht
  symm
  apply ac_hamiltonian_initial_unique (hFAC a t ha ht) (hGAC a t ha ht)
    (hFd.mono (fun u hu hm => hu (positive_of_mem_uIcc ha ht hm)))
    (hGd.mono (fun u hu hm => hu (positive_of_mem_uIcc ha ht hm)))
    (hK.mono (fun u hu hm => hu (positive_of_mem_uIcc ha ht hm))) (hFs t ht)
  rw [hFa,hGa]

/-- A named choice of the proved initial-value solution with the original K. -/
def hamiltonianIVP (K : ℝ → Mat4) (a : ℝ) (ha : 0<a)
    (hKloc : ∀ b>0,∀ c>0,IntervalIntegrable K volume b c)
    (hK : ∀ᵐ t,0<t → (K t).transpose*omega4+omega4*K t=0) : ℝ → Mat4 :=
  (hamiltonian_L1_initial_value ha hKloc hK).choose

theorem hamiltonianIVP_spec (K : ℝ → Mat4) (a : ℝ) (ha : 0<a)
    (hKloc : ∀ b>0,∀ c>0,IntervalIntegrable K volume b c)
    (hK : ∀ᵐ t,0<t → (K t).transpose*omega4+omega4*K t=0) :
    let F := hamiltonianIVP K a ha hKloc hK
    F a=1 ∧ LocallyACMatrixOnIoi F 0 ∧
      (∀ᵐ t,0<t → HasDerivAt F (K t*F t) t) ∧
      (∀ t>0,IsPaperSymplectic (F t)) ∧
      (∀ G : ℝ → Mat4, G a=1 → LocallyACMatrixOnIoi G 0 →
        (∀ᵐ t,0<t → HasDerivAt G (K t*G t) t) → ∀ t>0,G t=F t) :=
  (hamiltonian_L1_initial_value ha hKloc hK).choose_spec

end Mukanov

import Inflation.Modulation.RowOperatorBounds
import Inflation.Features.CorrelatedState

/-! Exact correlated feature response and scale-independent perturbation
bounds in the four physical row coordinates. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Features
open scoped Matrix.Norms.L2Operator

def covarianceRowForm (w : Row4) (V : Mat4) : ℝ := ∑ i : Phase,∑ j : Phase,w i*V i j*w j

def featureRowNumerator (w : Row4) (V : Mat4) (g : ℝ) : ℝ :=
  -2*g*w p*(∑ i : Phase,w i*V i q)+g^2*(w p)^2*V q q

def vacuumFeatureNumerator (w : Row4) (g : ℝ) : ℝ := -g*w q*w p+g^2*(w p)^2/2

def featureRowPerturbation (w : Row4) (E : Mat4) (g : ℝ) : ℝ :=
  -2*g*(w p*(∑ i : Phase,w i*E i q))+g^2*((w p)^2*E q q)

def vacuumFeatureLeading (w : Row4) (g : ℝ) : ℝ :=
  (-2*g*w q*w p+g^2*(w p)^2)/rowMass w

theorem rowMass_sum (w : Row4) : rowMass w=∑ i : Phase,(w i)^2 := by
  simp [rowMass_coordinates,Fintype.sum_prod_type,Fin.sum_univ_two]
  ring

theorem row_square_le_mass (w : Row4) (i : Phase) : (w i)^2≤rowMass w := by
  rw [rowMass_sum]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i)

theorem row_product_le_mass (w : Row4) (i j : Phase) : |w i*w j|≤rowMass w := by
  have hi := row_square_le_mass w i
  have hj := row_square_le_mass w j
  have hs := sq_nonneg (|w i|-|w j|)
  rw [abs_mul]
  nlinarith [sq_abs (w i),sq_abs (w j)]

theorem covarianceRowForm_vacuum (w : Row4) (E : Mat4) :
    covarianceRowForm w ((1/2 : ℝ) • (1 : Mat4)+E)=rowMass w/2+covarianceRowForm w E := by
  simp [covarianceRowForm,rowMass_coordinates,Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.one_apply]
  ring

theorem featureRowNumerator_vacuum (w : Row4) (E : Mat4) (g : ℝ) :
    featureRowNumerator w ((1/2 : ℝ) • (1 : Mat4)+E) g=
      vacuumFeatureNumerator w g+featureRowPerturbation w E g := by
  simp [featureRowNumerator,vacuumFeatureNumerator,featureRowPerturbation,p,q,
    Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.one_apply]
  ring

theorem covarianceRowForm_bound (w : Row4) (E : Mat4) (e : ℝ) (_he : 0≤e)
    (hE : ∀ i j,|E i j|≤e) : |covarianceRowForm w E|≤16*rowMass w*e := by
  have hterm (i j : Phase) : |w i*E i j*w j|≤rowMass w*e := by
    calc
      _ = |w i*w j| *|E i j| := by simp only [abs_mul];ring
      _ ≤ _ := mul_le_mul (row_product_le_mass w i j) (hE i j) (abs_nonneg _) (rowMass_nonneg w)
  calc
    _ ≤ ∑ i : Phase,|∑ j : Phase,w i*E i j*w j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Phase,∑ j : Phase,|w i*E i j*w j| :=
      Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Phase,∑ j : Phase,rowMass w*e :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm i j))
    _ = _ := by simp;ring

theorem feature_cross_bound (w : Row4) (E : Mat4) (e : ℝ) (_he : 0≤e)
    (hE : ∀ i j,|E i j|≤e) : |w p*(∑ i : Phase,w i*E i q)|≤4*rowMass w*e := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i : Phase,|w p*(w i*E i q)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Phase,rowMass w*e := by
      apply Finset.sum_le_sum
      intro i _
      have h := mul_le_mul (row_product_le_mass w p i) (hE i q) (abs_nonneg _) (rowMass_nonneg w)
      simpa only [mul_assoc,abs_mul] using h
    _ = _ := by simp;ring

theorem featureRowPerturbation_bound (w : Row4) (E : Mat4) (g e : ℝ) (he : 0≤e)
    (hE : ∀ i j,|E i j|≤e) :
    |featureRowPerturbation w E g|≤rowMass w*e*(8*|g|+g^2) := by
  have hc := feature_cross_bound w E e he hE
  have hs : |(w p)^2*E q q|≤rowMass w*e := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (row_square_le_mass w p) (hE q q) (abs_nonneg _) (rowMass_nonneg w)
  have h := norm_add_le (-2*g*(w p*(∑ i : Phase,w i*E i q))) (g^2*((w p)^2*E q q))
  simp only [Real.norm_eq_abs,abs_mul,abs_pow,abs_neg,sq_abs] at h
  norm_num at h
  have h1 := mul_le_mul_of_nonneg_left hc (mul_nonneg (by norm_num : (0 : ℝ)≤2) (abs_nonneg g))
  have h2 := mul_le_mul_of_nonneg_left hs (sq_nonneg g)
  dsimp [featureRowPerturbation]
  simp only [abs_mul,abs_pow,sq_abs] at h1 h2
  simp only [neg_mul] at h ⊢
  nlinarith only [h,h1,h2]

theorem vacuumFeatureNumerator_bound (w : Row4) (g : ℝ) :
    |vacuumFeatureNumerator w g|≤rowMass w*(|g|+g^2/2) := by
  have hprod := row_product_le_mass w q p
  have hsq := row_square_le_mass w p
  have h := abs_add_le (-g*w q*w p) (g^2*(w p)^2/2)
  simp only [abs_mul,abs_neg,abs_div,abs_pow,sq_abs] at h
  norm_num at h
  have h1 := mul_le_mul_of_nonneg_left hprod (abs_nonneg g)
  have h2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg g)
  dsimp [vacuumFeatureNumerator]
  rw [abs_mul] at h1
  simp only [neg_mul] at h ⊢
  nlinarith only [h,h1,h2]

theorem normalized_ratio_error (a n v A N V : ℝ)
    (ha : |a|≤A) (hn : |n|≤N) (hv : |v|≤V) (hV : V≤1/4) :
    |(a+n)/(1/2+v)-2*a|≤4*(N+2*A*V) := by
  have hA : 0≤A := (abs_nonneg _).trans ha
  have hN : 0≤N := (abs_nonneg _).trans hn
  have hV0 : 0≤V := (abs_nonneg _).trans hv
  have hvlo := (abs_le.mp hv).1
  have hb : (1/4 : ℝ)≤1/2+v := by linarith
  have hbpos : 0<1/2+v := lt_of_lt_of_le (by norm_num) hb
  have he : (a+n)/(1/2+v)-2*a=(n-2*a*v)/(1/2+v) := by
    apply (eq_div_iff hbpos.ne').mpr
    rw [sub_mul,div_mul_cancel₀ _ hbpos.ne']
    ring
  rw [he,abs_div,abs_of_pos hbpos]
  have hp := mul_le_mul ha hv (abs_nonneg _) hA
  have hnum : |n-2*a*v|≤N+2*A*V := by
    have hh := norm_sub_le n (2*a*v)
    norm_num [Real.norm_eq_abs,abs_mul] at hh
    nlinarith only [hh,hn,hp]
  apply (div_le_iff₀ hbpos).mpr
  have hnon : 0≤N+2*A*V := by positivity
  have hh := mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num : (0 : ℝ)≤4) hnon)
  nlinarith only [hnum,hh]

end Inflation.Modulation

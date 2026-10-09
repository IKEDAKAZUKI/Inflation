import Inflation.Bosonic.PartialTransposeCovariance

/-! Exact lowering weights for the actual binomial loss channel.
All transmissions, including eta=0 and eta=1, are retained without division. -/
noncomputable section
namespace Inflation.Bosonic
open Filter Topology InnerProductSpace
open scoped ComplexOrder ENNReal

lemma pure_loss_choose_lowering (m ell : ℕ) :
    (m+1:ℝ)*((m+ell+1).choose ell:ℝ)=
      (m+ell+1:ℝ)*((m+ell).choose ell:ℝ) := by
  have h := Nat.add_one_mul_choose_eq (m+ell) m
  have h1 : (m+ell).choose m=(m+ell).choose ell := Nat.choose_symm_add
  have h2 : (m+ell+1).choose (m+1)=(m+ell+1).choose ell :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [h1,h2] at h
  have hc := congrArg (fun n : ℕ=>(n:ℝ)) h
  push_cast at hc
  nlinarith

/-- The ladder intertwining coefficient before infinite moment sums. -/
theorem pure_loss_lowering_weight {eta : ℝ} (h0 : 0≤eta) (h1 : eta≤1) (m ell : ℕ) :
    Real.sqrt ((m:ℝ)+1)*pureLossWeight eta (m+ell+1) ell=
      Real.sqrt eta*Real.sqrt ((m+ell:ℕ)+1:ℝ)*pureLossWeight eta (m+ell) ell := by
  have hl : 0≤Real.sqrt ((m:ℝ)+1)*pureLossWeight eta (m+ell+1) ell :=
    mul_nonneg (Real.sqrt_nonneg _) (pure_loss_weight_nonneg _ _ _)
  have hr : 0≤Real.sqrt eta*Real.sqrt ((m+ell:ℕ)+1:ℝ)*pureLossWeight eta (m+ell) ell :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (pure_loss_weight_nonneg _ _ _)
  have hs : (Real.sqrt ((m:ℝ)+1)*pureLossWeight eta (m+ell+1) ell)^2=
      (Real.sqrt eta*Real.sqrt ((m+ell:ℕ)+1:ℝ)*pureLossWeight eta (m+ell) ell)^2 := by
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0≤(m:ℝ)+1),
      Real.sq_sqrt h0,Real.sq_sqrt (by positivity : 0≤((m+ell:ℕ)+1:ℝ)),
      pure_loss_weight_square h0 h1,pure_loss_weight_square h0 h1]
    have he : m+ell+1-ell=m+1 := by omega
    simp only [he,Nat.add_sub_cancel,pow_succ,Nat.cast_add,Nat.cast_one]
    linear_combination eta^m*(1-eta)^ell*eta*pure_loss_choose_lowering m ell
  nlinarith

/-- A finite lowering weight. Only k<=2 is needed for covariance. -/
def photonLoweringWeight (m : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => Real.sqrt ((m:ℝ)+1)*photonLoweringWeight (m+1) k

lemma photon_lowering_weight_nonneg (m k : ℕ) : 0≤photonLoweringWeight m k := by
  induction k generalizing m with
  | zero => simp [photonLoweringWeight]
  | succ k ih => exact mul_nonneg (Real.sqrt_nonneg _) (ih (m+1))

/-- Iterate the coefficient identity without dividing by sqrt eta. -/
theorem pure_loss_lowering_weights {eta : ℝ} (h0 : 0≤eta) (h1 : eta≤1) (m k ell : ℕ) :
    photonLoweringWeight m k*pureLossWeight eta (m+k+ell) ell=
      Real.sqrt eta^k*photonLoweringWeight (m+ell) k*pureLossWeight eta (m+ell) ell := by
  induction k generalizing m with
  | zero => simp [photonLoweringWeight]
  | succ k ih =>
    rw [photonLoweringWeight,photonLoweringWeight]
    have hi := ih (m+1)
    have hl := pure_loss_lowering_weight h0 h1 m ell
    have hidx1 : m+(k+1)+ell=(m+1)+k+ell := by omega
    have hidx2 : m+1+ell=m+ell+1 := by omega
    rw [hidx2] at hi
    rw [hidx1,mul_assoc,hi]
    simp only [pow_succ]
    linear_combination Real.sqrt eta^k*photonLoweringWeight (m+ell+1) k*hl

/-- Two ladder legs give the coefficient for every second moment. -/
theorem pure_loss_paired_lowering_weights {eta : ℝ} (h0 : 0≤eta) (h1 : eta≤1)
    (m a b ell : ℕ) :
    (photonLoweringWeight m a*photonLoweringWeight m b)*
      (pureLossWeight eta (m+a+ell) ell*pureLossWeight eta (m+b+ell) ell)=
      (Real.sqrt eta)^(a+b)*(photonLoweringWeight (m+ell) a*photonLoweringWeight (m+ell) b)*
      pureLossWeight eta (m+ell) ell^2 := by
  have ha := pure_loss_lowering_weights h0 h1 m a ell
  have hb := pure_loss_lowering_weights h0 h1 m b ell
  calc
    _ = (photonLoweringWeight m a*pureLossWeight eta (m+a+ell) ell)*
      (photonLoweringWeight m b*pureLossWeight eta (m+b+ell) ell) := by ring
    _ = _ := by rw [ha,hb,pow_add]; ring

end Inflation.Bosonic

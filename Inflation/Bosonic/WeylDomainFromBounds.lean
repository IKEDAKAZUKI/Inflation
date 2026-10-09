import Inflation.Bosonic.WeylMomentSlopes

/-! Recover the original unbounded quadrature domain from finite bounded-Weyl
quadratic limits. Finite sums of adjoint slope columns give the needed lower
semicontinuity. No unbounded moment limit is postulated. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Bosonic
open InnerProductSpace FockTraceClass Filter Topology
open scoped ENNReal ComplexOrder

lemma density_weyl_slope_adjoint (rho : FockDensity (ℕ × ℕ)) (a : JointQuadratureDirection)
    (t : ℝ) (x : FockSpace (ℕ × ℕ)) :
    (densityWeylSlope rho a t).adjoint x = CFC.sqrt rho.operator
      ((t : ℂ)⁻¹ • (jointWeyl ((-t) • a) x-x)) := by
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  have hq : (CFC.sqrt rho.operator).adjoint=CFC.sqrt rho.operator :=
    (CFC.sqrt_nonneg rho.operator).isSelfAdjoint
  have hpair (z : FockSpace (ℕ × ℕ)) :
      inner ℂ (CFC.sqrt rho.operator z) y=inner ℂ z (CFC.sqrt rho.operator y) := by
    rw [← hq,ContinuousLinearMap.adjoint_inner_left,hq]
  rw [hpair]
  simp only [densityWeylSlope,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply,inner_smul_right,inner_sub_right,inner_smul_left,
    inner_sub_left,Complex.star_def,map_inv₀,Complex.conj_ofReal]
  rw [joint_weyl_flow_pairing]

/-- The differentiable vectors here are finite original number kets. The
output square root only acts as an already bounded operator. -/
lemma density_weyl_adjoint_column_limit (rho : FockDensity (ℕ × ℕ))
    (i : TwoModeQuadratureIndex) (k : ℕ × ℕ) :
    Tendsto (fun t : ℝ => (densityWeylSlope rho (quadratureDirection i) t).adjoint (ket k))
      (𝓝[≠] 0) (𝓝 ((-Complex.I) • CFC.sqrt rho.operator (quadratureProbe i k))) := by
  have h := joint_weyl_common_generator (quadratureDirection i) (ket k)
    (fun j => quadratureProbe j k) (fun j => quadrature_ket_graph j k)
  rw [quadrature_direction_sum] at h
  have hn := h.scomp_of_eq (0 : ℝ) (hasDerivAt_id (0 : ℝ)).neg (by simp)
  have hl := hn.tendsto_slope_zero
  have hp := ((CFC.sqrt rho.operator).continuous.tendsto _).comp hl
  convert! hp using 1 <;>
    simp only [Function.comp_def,Pi.neg_apply,zero_add,neg_zero,zero_smul,joint_weyl_zero,
    ContinuousLinearMap.id_apply,id_eq,RCLike.real_smul_eq_coe_smul (K:=ℂ),
    Complex.ofReal_inv,RCLike.ofReal_inv,map_one,map_neg,map_smul,neg_smul,one_smul,density_weyl_slope_adjoint] <;> rfl

lemma fock_hs_adjoint_square {ι κ : Type*} (A : FockSpace ι →L[ℂ] FockSpace κ)
    (hA : IsFockHilbertSchmidt A) : fockHSSquare A.adjoint=fockHSSquare A := by
  rw [← hs_norm_sq,← hs_norm_sq,(hs_adjoint A hA).2]

/-- Each finite row norm sum is controlled before taking an infinite sum. -/
theorem quadrature_root_rows_finite_bound (rho : FockDensity (ℕ × ℕ))
    (i : TwoModeQuadratureIndex) (B : ℝ)
    (hB : Tendsto (fun t : ℝ => 2*(1-(densityWeylCharacteristic rho (t • quadratureDirection i)).re)/t^2)
      (𝓝[≠] 0) (𝓝 B)) (s : Finset (ℕ × ℕ)) :
    (∑ k ∈ s, ‖CFC.sqrt rho.operator (quadratureProbe i k)‖^2) ≤ B := by
  have hl : Tendsto (fun t : ℝ => ∑ k ∈ s,
        ‖(densityWeylSlope rho (quadratureDirection i) t).adjoint (ket k)‖^2)
      (𝓝[≠] 0) (𝓝 (∑ k ∈ s, ‖CFC.sqrt rho.operator (quadratureProbe i k)‖^2)) := by
    apply tendsto_finset_sum
    intro k hk
    simpa only [norm_smul,norm_neg,Complex.norm_I,one_mul] using
      (density_weyl_adjoint_column_limit rho i k).norm.pow 2
  apply le_of_tendsto_of_tendsto hl hB
  exact Filter.Eventually.of_forall (fun t => by
    have hh := density_weyl_slope_hs rho (quadratureDirection i) t
    have hb := ((hs_adjoint _ hh).1).sum_le_tsum s (fun _ _ => sq_nonneg _)
    change (∑ k ∈ s, ‖(densityWeylSlope rho (quadratureDirection i) t).adjoint (ket k)‖^2) ≤
      fockHSSquare (densityWeylSlope rho (quadratureDirection i) t).adjoint at hb
    rw [fock_hs_adjoint_square _ hh,density_weyl_slope_square] at hb
    exact hb)

/-- Row summability of the SAME original positive square root is derived. -/
theorem quadrature_root_rows_summable (rho : FockDensity (ℕ × ℕ))
    (i : TwoModeQuadratureIndex) (B : ℝ)
    (hB : Tendsto (fun t : ℝ => 2*(1-(densityWeylCharacteristic rho (t • quadratureDirection i)).re)/t^2)
      (𝓝[≠] 0) (𝓝 B)) :
    Summable (fun k => ‖CFC.sqrt rho.operator (quadratureProbe i k)‖^2) :=
  summable_of_sum_le (fun _ => sq_nonneg _) (quadrature_root_rows_finite_bound rho i B hB)

lemma quadrature_root_row_graph (rho : FockDensity (ℕ × ℕ)) (i : TwoModeQuadratureIndex)
    (hr : Summable (fun k => ‖CFC.sqrt rho.operator (quadratureProbe i k)‖^2))
    (x : FockSpace (ℕ × ℕ)) :
    HasQuadratureImage i (CFC.sqrt rho.operator x)
      (fockRowOperator (fun k => CFC.sqrt rho.operator (quadratureProbe i k)) hr x) := by
  intro k
  rw [fock_row_operator_apply]
  have hq : (CFC.sqrt rho.operator).adjoint=CFC.sqrt rho.operator :=
    (CFC.sqrt_nonneg rho.operator).isSelfAdjoint
  rw [← hq,ContinuousLinearMap.adjoint_inner_left,quadrature_probe_pairing,hq]

/-- Original spectral finite energy follows from bounded characteristic
quadratic limits in the four coordinate directions. No covariance premise. -/
theorem finite_energy_of_weyl_quadratic_limits (rho : FockDensity (ℕ × ℕ))
    (B : TwoModeQuadratureIndex → ℝ)
    (hB : ∀ i, Tendsto (fun t : ℝ => 2*(1-(densityWeylCharacteristic rho (t • quadratureDirection i)).re)/t^2)
      (𝓝[≠] 0) (𝓝 (B i))) : HasFiniteFockEnergy rho.operator := by
  let rows := fun i k => CFC.sqrt rho.operator (quadratureProbe i k)
  have hr (i) : Summable (fun k => ‖rows i k‖^2) := quadrature_root_rows_summable rho i (B i) (hB i)
  exact finite_energy_of_quadrature_sqrt_images rho.operator rho.positive
    (fun i => fockRowOperator (rows i) (hr i)) (fun i => (fock_row_operator_hs _ (hr i)).1)
    (fun i k => quadrature_root_row_graph rho i (hr i) (ket k))

end Inflation.Bosonic

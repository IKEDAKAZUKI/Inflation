import Inflation.Modulation.AdjointReduction

/-! The regular-singular change of variables and the
location of the stable exponents, including the repeated-root threshold. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation

def phaseIndex (i : Phase) : Fin 4 := ⟨2*i.1.val+i.2.val,by omega⟩

def lateResidue (r m : ℝ) : Mat4 := fun i j =>
  (!![0,-1,r,0; 0,3,0,0; 0,0,0,-1; 0,-r,physicalMassSq r m,3])
    (phaseIndex i) (phaseIndex j)

def latePerturbation : Mat4 := fun i j =>
  if (i=(0,1) ∧ j=(0,0)) ∨ (i=(1,1) ∧ j=(1,0)) then 1 else 0

def lateScaling (x : ℝ) : Mat4 := Matrix.diagonal (fun i : Phase => if i.2=0 then x else x^2)
def lateScalingDerivative (x : ℝ) : Mat4 := Matrix.diagonal (fun i : Phase => if i.2=0 then 1 else 2*x)

/-- The regular-singular coordinate identity for the Mukhanov-Sasaki generator. -/
theorem original_late_rescaling (r m x : ℝ) (hx : x ≠ 0) :
    x • (lateScalingDerivative x+lateScaling x*msGenerator x r (physicalMassSq r m))=
      (lateResidue r m+x^2 • latePerturbation)*lateScaling x := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [phaseIndex,lateScaling,lateScalingDerivative,lateResidue,latePerturbation,
      msGenerator,fromBlocks,Mat2.ofEntries,Matrix.diagonal,Matrix.mul_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two] <;> field_simp [hx] <;> simp_all <;> ring

/-- The characteristic factors of the late-time residue matrix. -/
def residuePolynomial (r m z : ℂ) : ℂ := z*(z-3)*(z^2-3*z+(m^2+r^2))

/-- Direct coordinate elimination proves that every nonzero eigenvector has
one of the four residue eigenvalues. -/
theorem residue_eigenvalue_factors (r m : ℝ) (_hr : r ≠ 0)
    (z a b c d : ℂ) (hv : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0)
    (h0 : -b+(r : ℂ)*c=z*a) (h1 : 3*b=z*b)
    (h2 : -d=z*c) (h3 : -(r : ℂ)*b+(physicalMassSq r m : ℝ)*c+3*d=z*d) :
    z=0 ∨ z=3 ∨ z^2-3*z+(physicalMassSq r m : ℝ)=0 := by
  by_cases hz : z=0
  · exact Or.inl hz
  by_cases hz3 : z=3
  · exact Or.inr (Or.inl hz3)
  have hb : b=0 := by
    have hp : (z-3)*b=0 := by linear_combination -h1
    exact (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hz3)
  have hd : d= -z*c := by linear_combination -h2
  have hc : c ≠ 0 := by
    intro hc
    have hd0 : d=0 := by simp [hd,hc]
    have ha0 : a=0 := by
      have hh : z*a=0 := by simpa [hb,hc] using h0.symm
      exact (mul_eq_zero.mp hh).resolve_left hz
    simp_all
  right; right
  have hp : (z^2-3*z+(physicalMassSq r m : ℝ))*c=0 := by
    rw [hb,hd] at h3
    linear_combination h3
  exact (mul_eq_zero.mp hp).resolve_right hc

/-- Every entropy-sector eigenvalue has positive real part for M²>0.
The proof includes the double eigenvalue at M²=9/4. -/
theorem stable_quadratic_root (M : ℝ) (hM : 0<M) (z : ℂ)
    (hz : z^2-3*z+(M : ℂ)=0) : 0<z.re := by
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp [pow_two,Complex.mul_re,Complex.mul_im] at hre him
  by_cases hi : z.im=0
  · rw [hi] at hre
    by_contra! hbad
    nlinarith [sq_nonneg z.re]
  · have hfac : z.im*(2*z.re-3)=0 := by nlinarith [him]
    have hzre := (mul_eq_zero.mp hfac).resolve_left hi
    linarith

/-- Zero is a simple characteristic root. -/
theorem residue_zero_simple (r m : ℝ) (hr : r ≠ 0) :
    -3*physicalMassSq r m ≠ 0 := by
  have hp := physicalMassSq_pos r m hr
  positivity

def decayGap (r m : ℝ) : ℝ := 3/2-Real.sqrt (9/4-physicalMassSq r m)

/-- The decay gap is positive throughout the parameter domain, including light modes. -/
theorem decayGap_bounds (r m : ℝ) (hr : r ≠ 0) :
    0<decayGap r m ∧ decayGap r m≤3/2 := by
  have hp := physicalMassSq_pos r m hr
  have hn := Real.sqrt_nonneg (9/4-physicalMassSq r m)
  have hs : Real.sqrt (9/4-physicalMassSq r m)<(3/2 : ℝ) := by
    apply (Real.sqrt_lt' (by norm_num : (0 : ℝ)<3/2)).mpr
    nlinarith
  unfold decayGap
  constructor <;> linarith

theorem heavy_decayGap (r m : ℝ) (h : 9/4≤physicalMassSq r m) : decayGap r m=3/2 := by
  rw [decayGap,Real.sqrt_eq_zero_of_nonpos (by linarith)]
  ring

/-- The decay gap uses the principal complex square root. Its real part equals the
nonnegative real square root, including negative discriminants. -/
theorem decayGap_principal_square_root (r m : ℝ) :
    decayGap r m=3/2-(Complex.sqrt ((9/4-physicalMassSq r m : ℝ) : ℂ)).re := by
  rw [Complex.re_sqrt_ofReal]
  rfl

end Inflation.Modulation

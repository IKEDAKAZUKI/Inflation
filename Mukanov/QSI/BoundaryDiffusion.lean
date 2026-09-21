import Mukanov.QSI.ShellDiffusion

namespace Mukanov
open scoped ComplexOrder Matrix.Norms.L2Operator

/-- The two-parameter shell chart preserves the exact quantum CP boundary.
It is not a replacement for identifying the manuscript Hankel amplitudes. -/
noncomputable def qsiBoundaryDiffusion (s q : ℝ) : Mat2 :=
  qsiDiffusionMatrix (3*s) (3*q) (3*(q^2+1/4)/s)

/-- A signed normalized shell has strictly positive field norm. -/
theorem qsiShell_normSq_pos_of_signed {phi pi : ℂ}
    (hW : (star phi*pi).im = (-1/2 : ℝ)) : 0 < Complex.normSq phi := by
  have hn := Complex.normSq_nonneg phi
  by_contra h
  have hz : Complex.normSq phi = 0 := le_antisymm (le_of_not_gt h) hn
  have hp : phi = 0 := Complex.normSq_eq_zero.mp hz
  norm_num [hp] at hW

/-- Preserve the relation between all three diffusion entries, rather than
checking CP on a Cartesian interval box that crosses the boundary. -/
theorem qsiShell_momentum_normSq {phi pi : ℂ}
    (hW : (star phi*pi).im = (-1/2 : ℝ)) :
    Complex.normSq pi = ((star phi*pi).re^2+1/4)/Complex.normSq phi := by
  have hs := qsiShell_normSq_pos_of_signed hW
  have h := complex_shell_gram_determinant phi pi
  rw [hW] at h
  apply (eq_div_iff hs.ne').mpr
  nlinarith

/-- Exact equality for the original amplitudes, not for nearby normalized
surrogates. Proving hW for the actual Hankel functions remains independent. -/
theorem qsiShellDiffusion_eq_boundary {phi pi : ℂ}
    (hW : (star phi*pi).im = (-1/2 : ℝ)) :
    qsiShellDiffusion phi pi =
      qsiBoundaryDiffusion (Complex.normSq phi) (star phi*pi).re := by
  unfold qsiShellDiffusion qsiShellQQ qsiShellQP qsiShellPP qsiBoundaryDiffusion
  rw [qsiShell_momentum_normSq hW]
  congr 1
  ring

theorem qsiBoundaryDiffusion_det {s : ℝ} (hs : 0 < s) (q : ℝ) :
    Matrix.det (qsiBoundaryDiffusion s q) = (9/4 : ℝ) := by
  simp [qsiBoundaryDiffusion,qsiDiffusionMatrix,Mat2.ofEntries,Matrix.det_fin_two]
  field_simp [hs.ne']
  ring

/-- A real Gram factor for the normalized boundary chart. -/
noncomputable def qsiBoundaryRealFactor (s q : ℝ) : Mat2 :=
  Mat2.ofEntries (Real.sqrt s) 0 (q/Real.sqrt s) (1/(2*Real.sqrt s))

theorem qsiBoundaryDiffusion_real_factor {s : ℝ} (hs : 0 < s) (q : ℝ) :
    qsiBoundaryDiffusion s q =
      (3:ℝ) • (qsiBoundaryRealFactor s q * (qsiBoundaryRealFactor s q).transpose) := by
  have hr := Real.sq_sqrt hs.le
  have hn := (Real.sqrt_pos.mpr hs).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qsiBoundaryDiffusion,qsiBoundaryRealFactor,qsiDiffusionMatrix,
      Mat2.ofEntries,Matrix.mul_apply,Matrix.transpose_apply,Mat2.transpose,Matrix.vecMul,dotProduct,Fin.sum_univ_two] <;>
    field_simp [hs.ne',hn] <;> (try simp only [← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im]) <;> nlinarith [hr]

noncomputable def qsiBoundaryComplexVector (s q : ℝ) : Quad → ℂ :=
  ![(Real.sqrt s : ℂ), (q/Real.sqrt s : ℝ) - (1/(2*Real.sqrt s) : ℝ)*Complex.I]

/-- Exact rank-one microscopic CP factorization, including its sign. -/
theorem qsiBoundaryDiffusion_cp_factor {s : ℝ} (hs : 0 < s) (q : ℝ) :
    qsiInfinitesimalCP (qsiBoundaryDiffusion s q) =
      (3:ℂ) • Matrix.vecMulVec (qsiBoundaryComplexVector s q)
        (star (qsiBoundaryComplexVector s q)) := by
  have hr := Real.sq_sqrt hs.le
  have hn := (Real.sqrt_pos.mpr hs).ne'
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [qsiInfinitesimalCP,qsiBoundaryDiffusion,qsiBoundaryComplexVector,
      qsiDiffusionMatrix,Mat2.ofEntries,Mat2.omega,complexify2,Matrix.vecMulVec,
      Complex.mul_re,Complex.mul_im] <;>
    field_simp [hs.ne',hn] <;> (try simp only [← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im]) <;> nlinarith [hr]

theorem qsiBoundaryDiffusion_cp {s : ℝ} (hs : 0 < s) (q : ℝ) :
    (qsiInfinitesimalCP (qsiBoundaryDiffusion s q)).PosSemidef := by
  rw [qsiBoundaryDiffusion_cp_factor hs]
  exact (Matrix.posSemidef_vecMulVec_self_star _).smul (by norm_num : (0:ℂ) ≤ 3)

theorem qsiBoundaryDiffusion_posSemidef {s : ℝ} (hs : 0 < s) (q : ℝ) :
    (qsiBoundaryDiffusion s q).PosSemidef := by
  rw [qsiBoundaryDiffusion_real_factor hs]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,Mat2.transpose] using
    (Matrix.posSemidef_self_mul_conjTranspose (qsiBoundaryRealFactor s q)).smul
      (by norm_num : (0:ℝ) ≤ 3)

/-- The Cartesian-box obstruction is a proved regression, not a numerical
counterexample to the original physical diffusion. -/
theorem qsiBoundaryDiffusion_lower_pp_not_cp {s e : ℝ} (hs : 0 < s) (he : 0 < e) (q : ℝ) :
    ¬(qsiInfinitesimalCP (qsiDiffusionMatrix (3*s) (3*q) (3*(q^2+1/4)/s-e))).PosSemidef := by
  intro h
  have hd := h.det_nonneg
  rw [qsiInfinitesimalCP_det] at hd
  have hr : Matrix.det (qsiDiffusionMatrix (3*s) (3*q) (3*(q^2+1/4)/s-e)) - 9/4 = -3*s*e := by
    simp [qsiDiffusionMatrix,Mat2.ofEntries,Matrix.det_fin_two]
    field_simp [hs.ne']
    ring
  rw [hr] at hd
  have hreal : (0:ℝ) ≤ -3*s*e := by exact_mod_cast hd
  nlinarith [mul_pos hs he]

end Mukanov

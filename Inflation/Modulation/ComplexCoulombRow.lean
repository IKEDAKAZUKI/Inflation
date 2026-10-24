import Inflation.Modulation.AsymptoticCalculus
import Inflation.Modulation.CoulombRows
import Inflation.Modulation.EndpointRemainders

/-! Complex amplitudes avoid branch choices for Coulomb phases. The exact
Gram quantities are preserved under a vanishing row error. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Inflation.Modulation
open Filter Topology Features

 def complexCoulombRow (P Q : ℂ) : Row4 :=
  packRow (2*(P+Q).re) (2*(P+Q).im) (2*(Q-P).im) (2*(P-Q).re)

 theorem complexCoulombRow_mass (P Q : ℂ) :
    rowMass (complexCoulombRow P Q)=8*(‖P‖^2+‖Q‖^2) := by
  rw [rowMass_coordinates,Complex.sq_norm,Complex.sq_norm]
  dsimp [complexCoulombRow,packRow]
  simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.normSq_apply]
  ring

 theorem complexCoulombRow_det (P Q : ℂ) :
    rowDet (complexCoulombRow P Q)=4*(‖P‖^2-‖Q‖^2) := by
  rw [Complex.sq_norm,Complex.sq_norm]
  dsimp [rowDet,rowArea,systemRow,environmentRow,complexCoulombRow,packRow]
  simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.normSq_apply]
  ring

 theorem complexCoulombRow_bound (P Q : ℂ) (i : Phase) :
    ‖complexCoulombRow P Q i‖≤2*(‖P‖+‖Q‖) := by
  have ha := (Complex.abs_re_le_norm (P+Q)).trans (norm_add_le P Q)
  have hb := (Complex.abs_im_le_norm (P+Q)).trans (norm_add_le P Q)
  have hc := (Complex.abs_im_le_norm (Q-P)).trans (norm_sub_le Q P)
  have hd := (Complex.abs_re_le_norm (P-Q)).trans (norm_sub_le P Q)
  simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im] at ha hb hc hd
  rcases i with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    dsimp [complexCoulombRow,packRow]
  all_goals rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  all_goals linarith

 def physicalLeadingPlus (r m x : ℝ) : ℂ :=
  connectionPlus (legendreEndpointCoefficient r (physicalMassSq r m)) r*
    unitPhase x*imaginaryPower (r/2) x

 def physicalLeadingMinus (r m x : ℝ) : ℂ :=
  connectionMinus (legendreEndpointCoefficient r (physicalMassSq r m)) r*
    unitPhase x*imaginaryPower (-r/2) x

 def physicalLeadingRow (r m x : ℝ) : Row4 :=
  complexCoulombRow (physicalLeadingPlus r m x) (physicalLeadingMinus r m x)

 @[simp] theorem physicalLeadingPlus_norm (r m x : ℝ) :
    ‖physicalLeadingPlus r m x‖=‖connectionPlus (legendreEndpointCoefficient r (physicalMassSq r m)) r‖ := by
  simp [physicalLeadingPlus,norm_mul,imaginaryPower_norm]

 @[simp] theorem physicalLeadingMinus_norm (r m x : ℝ) :
    ‖physicalLeadingMinus r m x‖=‖connectionMinus (legendreEndpointCoefficient r (physicalMassSq r m)) r‖ := by
  simp [physicalLeadingMinus,norm_mul,imaginaryPower_norm]

 theorem physicalLeadingRow_gram (r m x : ℝ) :
    rowMass (physicalLeadingRow r m x)=8*
      (‖connectionPlus (legendreEndpointCoefficient r (physicalMassSq r m)) r‖^2+
       ‖connectionMinus (legendreEndpointCoefficient r (physicalMassSq r m)) r‖^2) ∧
    rowDet (physicalLeadingRow r m x)=4*
      (‖connectionPlus (legendreEndpointCoefficient r (physicalMassSq r m)) r‖^2-
       ‖connectionMinus (legendreEndpointCoefficient r (physicalMassSq r m)) r‖^2) := by
  simp [physicalLeadingRow,complexCoulombRow_mass,complexCoulombRow_det]

 theorem physicalLeadingRow_bounded (r m : ℝ) :
    ∃ C : ℝ, ∀ x i, ‖physicalLeadingRow r m x i‖≤C := by
  refine ⟨2*(‖connectionPlus (legendreEndpointCoefficient r (physicalMassSq r m)) r‖+
    ‖connectionMinus (legendreEndpointCoefficient r (physicalMassSq r m)) r‖),?_⟩
  intro x i
  simpa only [physicalLeadingRow,physicalLeadingPlus_norm,physicalLeadingMinus_norm] using!
    complexCoulombRow_bound (physicalLeadingPlus r m x) (physicalLeadingMinus r m x) i

 theorem gram_limits_of_row_approximation (w v : ℝ → Row4) (C D d : ℝ)
    (he : Tendsto (fun x => w x-v x) atTop (𝓝 0))
    (hv : ∀ x i, ‖v x i‖≤C)
    (hm : ∀ x,rowMass (v x)=D) (hd : ∀ x,rowDet (v x)=d) :
    Tendsto (fun x => rowMass (w x)) atTop (𝓝 D) ∧
    Tendsto (fun x => rowDet (w x)) atTop (𝓝 d) := by
  have hi (i : Phase) : Tendsto (fun x => w x i-v x i) atTop (𝓝 (0:ℝ)) :=
    (tendsto_pi_nhds.mp he) i
  have hp (i j : Phase) := bounded_approx_product atTop
    (fun x => w x i) (fun x => w x j) (fun x => v x i) (fun x => v x j)
    C C (hi i) (hi j) (fun x => hv x i) (fun x => hv x j)
  constructor
  · have h := (((hp (0,0) (0,0)).add (hp (0,1) (0,1))).add
      (hp (1,0) (1,0))).add (hp (1,1) (1,1)) |>.add_const D
    convert! h using 1
    · funext x
      rw [← hm x,rowMass_coordinates,rowMass_coordinates]
      ring
    · simp
  · have h := ((hp (0,0) (1,1)).sub (hp (0,1) (1,0))).add_const d
    convert! h using 1
    · funext x
      rw [← hd x]
      dsimp [rowDet,rowArea,systemRow,environmentRow]
      ring
    · simp

end Inflation.Modulation

import Mukanov.FiniteTurn.RationalCellData

/-! Exact finite endpoint and connection data for piecewise polynomial cells. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mukanov

abbrev IntegerMatrixAnchor := Phase → Phase → ℤ

def integerPolynomialAt : List ℤ → ℤ → ℤ
  | [],_ => 0
  | a::p,x => a+x*integerPolynomialAt p x

def integerMatrixAnchorAt (P : IntegerMatrixPolynomial) (x : ℤ) : IntegerMatrixAnchor :=
  fun i j => integerPolynomialAt (P i j) x

def anchorReal (A : IntegerMatrixAnchor) : Mat4 :=
  fun i j => (A i j:ℝ)/(cellDenominator:ℝ)

def initialCellAnchor : IntegerMatrixAnchor := fun i j => if i=j then cellDenominator else 0

def FiniteTurnCellData.leftAnchor (c : FiniteTurnCellData) : IntegerMatrixAnchor :=
  integerMatrixAnchorAt c.propagator (-1)

def FiniteTurnCellData.rightAnchor (c : FiniteTurnCellData) : IntegerMatrixAnchor :=
  integerMatrixAnchorAt c.propagator 1

def AnchoredCellChain (a : ℚ) (A : IntegerMatrixAnchor) (b : ℚ) (B : IntegerMatrixAnchor) :
    List FiniteTurnCellData → Prop
  | [] => a=b ∧ ∀ i j,A i j=B i j
  | c::cells => c.left=a ∧ (∀ i j,c.leftAnchor i j=A i j) ∧
      AnchoredCellChain c.right c.rightAnchor b B cells

instance (a b : ℚ) (A B : IntegerMatrixAnchor) (cells : List FiniteTurnCellData) :
    Decidable (AnchoredCellChain a A b B cells) := by
  induction cells generalizing a A with
  | nil => unfold AnchoredCellChain; infer_instance
  | cons c cells ih =>
    unfold AnchoredCellChain
    haveI := ih c.right c.rightAnchor
    infer_instance

theorem integer_polynomial_at_cast (p : List ℤ) (x : ℤ) :
    (integerPolynomialAt p x:ℝ)=integerPolynomial p (x:ℝ) := by
  induction p with
  | nil => simp [integerPolynomialAt,integerPolynomial]
  | cons a p ih => simp [integerPolynomialAt,integerPolynomial,ih]

theorem initial_cell_anchor_real : anchorReal initialCellAnchor=(1:Mat4) := by
  ext i j
  by_cases h : i=j <;> simp [anchorReal,initialCellAnchor,Matrix.one_apply,h,cellDenominator]

theorem anchor_real_eq {A B : IntegerMatrixAnchor} (h : ∀ i j,A i j=B i j) :
    anchorReal A=anchorReal B := by
  ext i j
  rw [anchorReal,h,anchorReal]

theorem anchored_cell_chain_append (a b c : ℚ) (A B C : IntegerMatrixAnchor)
    (xs ys : List FiniteTurnCellData)
    (hx : AnchoredCellChain a A b B xs) (hy : AnchoredCellChain b B c C ys) :
    AnchoredCellChain a A c C (xs++ys) := by
  induction xs generalizing a A with
  | nil =>
    rcases hx with ⟨hab,hAB⟩
    have he : A=B := by funext i j; exact hAB i j
    simpa only [List.nil_append,hab,he] using hy
  | cons x xs ih =>
    rcases hx with ⟨hleft,hstart,htail⟩
    exact ⟨hleft,hstart,ih _ _ htail⟩

end Mukanov

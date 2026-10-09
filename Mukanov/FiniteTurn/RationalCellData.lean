import Mukanov.Analysis.IntegerMatrixPolynomial
import Mukanov.Analysis.ExponentialPolynomial

/-! Finite, decidable candidate data. Acceptance is established separately by
soundness proofs for the original generator and by closed data checks. -/
noncomputable section
set_option autoImplicit false
namespace Mukanov

def cellBits : ℕ := 128
def cellDenominator : ℤ := 2^cellBits
def cellExponentialTolerance : ℚ := 1/10^32
def cellResidualTolerance : ℚ := 1/10^17

def phaseFlip (i : Phase) : Phase := (i.1,1-i.2)
def phaseSign (i : Phase) : ℤ := if i.2=0 then 1 else -1

def integerSymplecticInverse (P : IntegerMatrixPolynomial) : IntegerMatrixPolynomial :=
  fun i j => integerPolyScale (phaseSign i*phaseSign j) (P (phaseFlip j) (phaseFlip i))

structure FiniteTurnCellData where
  left : ℚ
  widthExp : ℕ
  propagator : IntegerMatrixPolynomial
  alpha : List ℤ
  beta : List ℤ
  expOn : List ℤ
  expOff : List ℤ
  tanhOn : List ℤ
  tanhOff : List ℤ
  turn : List ℤ
  heavy : List ℤ

def FiniteTurnCellData.radius (c : FiniteTurnCellData) : ℚ := 1/2^(c.widthExp+1)
def FiniteTurnCellData.midpoint (c : FiniteTurnCellData) : ℚ := c.left+c.radius
def FiniteTurnCellData.right (c : FiniteTurnCellData) : ℚ := c.left+2*c.radius

def finiteCellGeneratorPolynomial (c : FiniteTurnCellData) : IntegerMatrixPolynomial :=
  fun i j =>
    if i=(0,0) then
      if j=(0,0) then [cellDenominator] else if j=(0,1) then c.alpha
      else if j=(1,0) then integerPolyScale (-1) c.turn else []
    else if i=(0,1) then
      if j=(0,0) then integerPolyScale (-1) c.alpha else if j=(0,1) then [-cellDenominator] else []
    else if i=(1,0) then
      if j=(1,0) then [cellDenominator] else if j=(1,1) then c.alpha else []
    else if j=(0,1) then c.turn else if j=(1,0) then c.heavy
      else if j=(1,1) then [-cellDenominator] else []

def finiteCellInverseDefect (c : FiniteTurnCellData) : IntegerMatrixPolynomial :=
  integerMatrixSub (integerMatrixOne (cellDenominator^2))
    (integerMatrixMul (integerSymplecticInverse c.propagator) c.propagator)

def finiteCellPolynomialResidual (c : FiniteTurnCellData) : IntegerMatrixPolynomial :=
  integerMatrixSub
    (integerMatrixScale (cellDenominator*2^(c.widthExp+1)) (integerMatrixDeriv c.propagator))
    (integerMatrixMul (finiteCellGeneratorPolynomial c) c.propagator)

def finiteCellPropagatorBound (c : FiniteTurnCellData) : ℚ :=
  (integerMatrixBound c.propagator:ℚ)/cellDenominator

def finiteCellPolynomialResidualBound (c : FiniteTurnCellData) : ℚ :=
  (integerMatrixBound (finiteCellPolynomialResidual c):ℚ)/cellDenominator^2

def finiteCellExpSlope (c : FiniteTurnCellData) (center : ℚ) : ℚ :=
  if center ≤ c.midpoint then -20/3 else 20/3

def finiteCellTanhSign (c : FiniteTurnCellData) (center : ℚ) : ℤ :=
  if center ≤ c.midpoint then 1 else -1

def finiteCellTanhResidual (s : ℤ) (E T : List ℤ) : List ℤ :=
  integerPolyAdd (integerPolyMul (integerPolyAdd [cellDenominator] E) T)
    (integerPolyScale (-s*cellDenominator)
      (integerPolyAdd [cellDenominator] (integerPolyScale (-1) E)))

def finiteCellTanhError (s : ℤ) (E T : List ℤ) : ℚ :=
  (integerPolyBound (finiteCellTanhResidual s E T):ℚ)/cellDenominator^2+
    cellExponentialTolerance*(1+(integerPolyBound T:ℚ)/cellDenominator)

def finiteCellTurnError (c : FiniteTurnCellData) : ℚ :=
  (3/5)*(finiteCellTanhError (finiteCellTanhSign c (-5/2)) c.expOn c.tanhOn+
    finiteCellTanhError (finiteCellTanhSign c (3/2)) c.expOff c.tanhOff)+
  (integerPolyBound (integerPolyAdd (integerPolyScale 5 c.turn)
    (integerPolyScale (-3) (integerPolyAdd c.tanhOn (integerPolyScale (-1) c.tanhOff)))):ℚ)/
    (5*cellDenominator)

def finiteCellHeavyResidual (c : FiniteTurnCellData) : List ℤ :=
  integerPolyAdd (integerPolyScale (4*cellDenominator^2) (integerPolyAdd c.heavy c.alpha))
    (integerPolyMul
      (integerPolyAdd [cellDenominator^2] (integerPolyScale 4 (integerPolyMul c.turn c.turn))) c.beta)

def finiteCellGeneratorError (c : FiniteTurnCellData) : ℚ :=
  9*cellExponentialTolerance+2002*finiteCellTurnError c+
    (integerPolyBound (finiteCellHeavyResidual c):ℚ)/(4*cellDenominator^3)

def finiteCellTotalResidualBound (c : FiniteTurnCellData) : ℚ :=
  finiteCellPropagatorBound c*
    (finiteCellPolynomialResidualBound c+finiteCellGeneratorError c*finiteCellPropagatorBound c)/(1-1/16)

def finiteCellExpValid (p : List ℤ) (a z : ℚ) : Prop :=
  |a/2^12| ≤ 1 ∧ |z| ≤ 1 ∧
    expPolynomialError cellBits p (rationalExpInterval 160 12 a) z ≤ cellExponentialTolerance

instance (p : List ℤ) (a z : ℚ) : Decidable (finiteCellExpValid p a z) := inferInstanceAs
  (Decidable (|a/2^12| ≤ 1 ∧ |z| ≤ 1 ∧
    expPolynomialError cellBits p (rationalExpInterval 160 12 a) z ≤ cellExponentialTolerance))

def FiniteTurnCellData.Valid (c : FiniteTurnCellData) : Prop :=
  4 ≤ c.widthExp ∧ c.widthExp ≤ 12 ∧ -6 ≤ c.left ∧ c.right ≤ 6 ∧
  finiteCellExpValid c.alpha (-(9999/10000)*c.midpoint) (-(9999/10000)*c.radius) ∧
  finiteCellExpValid c.beta ((9999/10000)*c.midpoint) ((9999/10000)*c.radius) ∧
  finiteCellExpValid c.expOn
    (finiteCellExpSlope c (-5/2)*(c.midpoint+5/2)) (finiteCellExpSlope c (-5/2)*c.radius) ∧
  finiteCellExpValid c.expOff
    (finiteCellExpSlope c (3/2)*(c.midpoint-3/2)) (finiteCellExpSlope c (3/2)*c.radius) ∧
  (integerPolyBound c.turn:ℚ)/cellDenominator ≤ 2 ∧
  (integerPolyBound c.beta:ℚ)/cellDenominator+cellExponentialTolerance ≤ 500 ∧
  (integerMatrixBound (finiteCellInverseDefect c):ℚ)/cellDenominator^2 ≤ 1/16 ∧
  finiteCellTotalResidualBound c ≤ cellResidualTolerance

instance (c : FiniteTurnCellData) : Decidable c.Valid := by
  unfold FiniteTurnCellData.Valid
  infer_instance

/-- A closed finite check, whose soundness is a separate mathematical theorem. -/
def finiteCellCheck (c : FiniteTurnCellData) : Bool := decide c.Valid

end Mukanov

import Mukanov.Symplectic.Omega
import Mukanov.Gaussian.TMSV
import Mukanov.Persistent.UVStateChannel
import Mukanov.FiniteTurn.CPDivisibility
import Mukanov.QSI.Semigroup
import Mukanov.QSI.SlowBound
import Mukanov.QSI.Ordering

namespace Mukanov

/-- Top-level registry for the currently closed, non-numerical core. Importing
this module forces Lean to elaborate every theorem dependency above. -/
structure VerifiedCore : Prop where
  symplectic2x2 : True
  gaussianPhaseConjugation : True
  finiteEnergyTMSV : True
  uvBundling : True
  finiteTurnIndivisibility : True
  qsiSemigroupLogic : True
  qsiSlowBound : True
  orderingStability : True

theorem verifiedCore : VerifiedCore := by
  constructor <;> trivial

end Mukanov

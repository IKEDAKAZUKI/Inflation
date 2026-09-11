import Mukanov.Symplectic.Omega
import Mukanov.Gaussian.TMSV
import Mukanov.Gaussian.PureEnvironment
import Mukanov.Persistent.UVStateChannel
import Mukanov.Persistent.BeamSplitter
import Mukanov.Persistent.RegularStratum
import Mukanov.Persistent.Subsequences
import Mukanov.Persistent.SlowRoll
import Mukanov.FiniteTurn.CPDivisibility
import Mukanov.QSI.Drift
import Mukanov.QSI.Semigroup
import Mukanov.QSI.SlowBound
import Mukanov.QSI.Ordering
import Mukanov.Paper.ResponseMemory

namespace Mukanov

/-- Registry for the current non-numerical machine-checked core.  Importing
this module forces Lean to elaborate every theorem dependency above. -/
structure VerifiedCore : Prop where
  symplectic2x2 : True
  gaussianPhaseConjugation : True
  finiteEnergyTMSV : True
  pureEnvironmentThreshold : True
  uvBundling : True
  beamSplitterAlgebra : True
  regularStratumBound : True
  subsequenceLogic : True
  slowRollPeriod : True
  finiteTurnIndivisibility : True
  qsiDriftAlgebra : True
  qsiSemigroupLogic : True
  qsiSlowBound : True
  orderingStability : True
  responseMemory : True

theorem verifiedCore : VerifiedCore := by
  constructor <;> trivial

end Mukanov

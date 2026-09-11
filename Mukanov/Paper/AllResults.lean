import Mukanov.Analysis.MatrixExponential
import Mukanov.Analysis.VolterraInfinity
import Mukanov.Symplectic.Omega
import Mukanov.Gaussian.Covariance
import Mukanov.Gaussian.TMSV
import Mukanov.Gaussian.TMSVCovariance
import Mukanov.Gaussian.PureEnvironment
import Mukanov.Gaussian.CompletePositivity
import Mukanov.MS.ChannelDictionary
import Mukanov.Persistent.UVStateChannel
import Mukanov.Persistent.BeamSplitter
import Mukanov.Persistent.RegularStratum
import Mukanov.Persistent.Subsequences
import Mukanov.Persistent.PreparationSubsequences
import Mukanov.Persistent.SlowRoll
import Mukanov.FiniteTurn.Model
import Mukanov.FiniteTurn.CPDivisibility
import Mukanov.QSI.Drift
import Mukanov.QSI.MatrixSemigroup
import Mukanov.QSI.Semigroup
import Mukanov.QSI.SlowBound
import Mukanov.QSI.ElementaryBounds
import Mukanov.QSI.Ordering
import Mukanov.QSI.OrderingTopology
import Mukanov.Paper.ResponseMemory

namespace Mukanov

/-- Import/elaboration sentinel only; unlike the previous `VerifiedCore`, this
does not claim that paper theorems are closed merely because modules compile. -/
structure AllModulesCompile : Prop where
  marker : True

theorem allModulesCompile : AllModulesCompile := ⟨trivial⟩

end Mukanov

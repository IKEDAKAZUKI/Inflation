import Inflation.Gaussian.Invariants
import Inflation.Persistent.UVHypotheses

namespace Inflation.Paper

inductive MainResult
  | msGaussianCPTP | oneModeCPEB | phaseConjugatingEB | finiteEnergyEB
  | uvStateChannel | msUVHypotheses | bdIdentification | stateChannelNonconvergence
  | marginalEnvironmentPeriodicity | ebRevivalCPIndivisible | qsiSemigroup
  | qsiEBPersistence | qsiSlowBound | qsiAccuracyTime | qsiOppositeOrderings
  | qsiOpenOrderings | mainNonimplications
  deriving DecidableEq, Repr

def mainTargets : List MainResult :=
  [ .msGaussianCPTP, .oneModeCPEB, .phaseConjugatingEB, .finiteEnergyEB,
    .uvStateChannel, .msUVHypotheses, .bdIdentification, .stateChannelNonconvergence,
    .marginalEnvironmentPeriodicity, .ebRevivalCPIndivisible, .qsiSemigroup,
    .qsiEBPersistence, .qsiSlowBound, .qsiAccuracyTime, .qsiOppositeOrderings,
    .qsiOpenOrderings, .mainNonimplications ]

end Inflation.Paper

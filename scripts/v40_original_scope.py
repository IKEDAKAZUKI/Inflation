"""Literal source-facing boundaries for the additive v40 proof unit."""
from pathlib import Path
import re
from audit_common import lean_code

SPECS={
 'Mukanov/Paper/ReviewV40Spec.lean':{
  'OriginalOntoPositionRealization':['positionAnalysis.adjoint.comp positionAnalysis=ContinuousLinearMap.id','positionAnalysis.comp positionAnalysis.adjoint=ContinuousLinearMap.id'],
  'OriginalTheoremOne':['Matrix.det data.X ≤ 0','∀ (κ : Type) (T : FockTraceClass (ℕ × κ))','IsDensity T → IsSeparable (C.tensor κ T)'],
  'OriginalRankOneSameChannelIntegral':['Matrix.det X=0','X ≠ 0','1/2 ≤ Real.sqrt (Matrix.det Y)','(T : FockTraceClass ℕ)','C.map T=∫ q : ℝ','rankOnePreparedState X Y'],
  'OriginalRankOneEveryReferenceIntegral':['(κ : Type) (T : FockTraceClass (ℕ × κ))','Integrable','C.tensor κ T=∫ q : ℝ'],
  'OriginalRankOneZeroMeasurementNoise':['fockTrace (T.val * weyl (oneWeylPullback X xi))'],
 },
 'Mukanov/Paper/ReviewV40OperationalSpec.lean':{
  'OriginalStrongRankOneAdditivity':['HasSum (fun n => rankOneJointPVM','∀ x : FockSpace ℕ'],
  'OriginalStrongDerivativeTransport':['∀ x y : FockSpace ℕ','HasDisplacementGeneratorImage','HasDerivAt'],
  'OriginalRankOneQuadratureCore':['HasQuadratureImage i (exponentialProduct z w) (R i)','oneWeylPullback X xi'],
  'OriginalSharpBoundaryParameters':['ActualGaussianWeylLaw sharpBoundaryChannel (!![(1:ℝ),0;0,0] : Mat2) ((1/2:ℝ) • (1 : Mat2))','=(1/4:ℝ)','(!![(1:ℝ),0;0,0] : Mat2) ≠ 0','sharpBoundaryChannel.map sharpBoundaryInput ≠ sharpBoundaryChannel.map numberVacuum'],
  'OriginalRegularOutputMoments':['0 < Matrix.det Phi.X','0 < Matrix.det Phi.Y','HasFiniteFockEnergy (C.sourceTMSVOutput n hn).val','HasFockCovariance (C.sourceTMSVOutput n hn).val'],
  'OriginalAllRankPositivePTThreshold':['0 ≤ (C.sourceTMSVOutputPT n hn).val','Phi.toOneModeGaussianData.GaussianEBScalar'],
  'OriginalAllRankEBEquivalence':['C.IsEntanglementBreaking ↔ Phi.toOneModeGaussianData.GaussianEBScalar'],
  'OriginalAllRankSameSourceZero':['∀ (n : ℝ) (hn : 0 < n)','Real.log ‖C.sourceTMSVOutputPT n hn‖=0 ↔ C.IsEntanglementBreaking'],
  'OriginalAllRankSameSourcePositivePT':['0 ≤ (C.sourceTMSVOutputPT n hn).val ↔ C.IsEntanglementBreaking'],
  'OriginalAllRankExactEventSets':['{t : ℝ | 0 ≤ t ∧ Real.log ‖(C t).sourceTMSVOutputPT n hn‖=0}','{t : ℝ | 0 ≤ t ∧ (C t).IsEntanglementBreaking}'],
  'OriginalAllRankExtendedClocks':['physicalEventClock (fun t => Real.log ‖(C t).sourceTMSVOutputPT n hn‖=0)','physicalEventClock (fun t => (C t).IsEntanglementBreaking)'],
 }}

def compact(s):return re.sub(r'\s+','',s)

def validate_literals(root: Path):
    checked=0
    for path,contracts in SPECS.items():
        code=lean_code((root/path).read_text())
        for name,clauses in contracts.items():
            match=re.search(r'^def '+name+r' : Prop :=(.*?)(?=\ntheorem )',code,re.M|re.S)
            if not match:raise ValueError('Independent original statement missing: '+name)
            text=compact(match[1])
            for clause in clauses:
                if compact(clause) not in text:raise ValueError('Original scope weakened: '+name+' / '+clause)
            if name.startswith('OriginalAllRank') and any(x in text for x in ['HasJointMomentLaw','HasFockCovariance','HasFiniteFockEnergy','FiniteDimensional','[Countable']):
                raise ValueError('Original all-rank result acquired an output-domain or reference restriction: '+name)
            checked+=1
    proof=lean_code((root/'Mukanov/Bosonic/AllRankGaussianZero.lean').read_text())
    for token in ['gaussian_threshold_of_regularizations','D.tensor_positive','actual_regular_gaussian_moment_law','channel_source_positive_pt_threshold']:
        if token not in proof:raise ValueError('Constructive same-output regularization step missing: '+token)
    return checked

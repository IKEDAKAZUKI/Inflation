"""Source-facing h_S, energy-domain, same-output and clock boundaries."""
from pathlib import Path
import re
from audit_common import lean_code
SPECS={'Mukanov/Paper/ReviewV41Spec.lean':{
 'OriginalPositiveHamiltonianCanonicalization':['∀ (h : Mat2) (hh : h.PosDef)','Matrix.det (inputHamiltonianPreparationMatrix h)=1','Real.sqrt (Matrix.det h) • (1 : Mat2)'],
 'OriginalPositiveHamiltonianHilbertUnitary':['∃ U : FockSpace ℕ ≃ₗᵢ[ℂ] FockSpace ℕ','hamiltonianPreparation h hh = implementedOneChannel U','∀ (xi : WeylSpace) (x : FockSpace ℕ)','oneWeylPullback (inputHamiltonianPreparationMatrix h) xi'],
 'OriginalPositiveHamiltonianFullInputLaw':['(T : FockTraceClass ℕ) (xi : WeylSpace)','fockTrace (((hamiltonianPreparation h hh).map T).val * weyl xi)'],
 'OriginalPositiveHamiltonianReferenceInverse':['(kappa : Type) (T : FockTraceClass (ℕ × kappa))','(hamiltonianPreparation h hh).tensor kappa ((hamiltonianNormalization h hh).tensor kappa T) = T','(hamiltonianNormalization h hh).tensor kappa ((hamiltonianPreparation h hh).tensor kappa T) = T'],
 'OriginalMixedHamiltonianPreparationEnergy':['(rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator)','∃ hout : HasFiniteFockEnergy (channelOutputDensity (hamiltonianPreparation h hh) rho).operator','Real.sqrt (Matrix.det h) * quadraticInputEnergy (1 : Mat2) rho he'],
 'OriginalHamiltonianQuadratureForm':['∑ i : Fin 2, ∑ j : Fin 2, h i j *','quadratureOnSqrt rho.operator rho.positive he (0,i)','quadratureOnSqrt rho.operator rho.positive he (0,j)'],
 'OriginalPositiveHamiltonianGroundOffset':['∀ (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator)','Real.sqrt (Matrix.det h)/2 ≤ quadraticInputEnergy h rho he','∃ (rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator)'],
 'OriginalPositiveHamiltonianPreparedMoments':['HasFiniteFockEnergy (hamiltonianPreparedSource h hh n hn).operator','HasFockCovariance (hamiltonianPreparedSource h hh n hn).operator 0','(channelMomentCovariance (inputHamiltonianPreparationMatrix h) 0 (tmsvCovariance n))'],
 'OriginalPositiveHamiltonianSourceExcitation':['(hn : 0 < n)','Real.sqrt (Matrix.det h)/2','n*Real.sqrt (Matrix.det h)'],
 'OriginalPositiveHamiltonianLiteralBudget':['(E : ℝ), 0 < E →','n = E/Real.sqrt (Matrix.det h)','∑ i : Fin 2, ∑ j : Fin 2, h i j *','quadratureOnSqrt (hamiltonianPreparedSource h hh n hn).operator','Real.sqrt (Matrix.det h)/2 = E'],
 'OriginalHamiltonianPreparedSameOutput':['(hamiltonianInputChannel C h hh).sourceTMSVOutput n hn =','C.tensor ℕ (ofDensity (hamiltonianPreparedSource h hh n hn))'],
 'OriginalAllRankHamiltonianSameSourceZero':['ActualGaussianWeylLaw C Phi.X Phi.Y → Phi.Physical →','∀ (h : Mat2) (hh : h.PosDef) (n : ℝ) (hn : 0 < n)','Real.log ‖(hamiltonianInputChannel C h hh).sourceTMSVOutputPT n hn‖=0 ↔ C.IsEntanglementBreaking'],
 'OriginalAllRankHamiltonianSameSourcePositivePT':['0 ≤ ((hamiltonianInputChannel C h hh).sourceTMSVOutputPT n hn).val ↔ C.IsEntanglementBreaking'],
 'OriginalAllRankHamiltonianBudgetWitness':['(E : ℝ), 0 < E → ¬ C.IsEntanglementBreaking →','Real.sqrt (Matrix.det h)/2 ≤ E','¬ 0 ≤ ((hamiltonianInputChannel C h hh).sourceTMSVOutputPT n hn).val','0 < Real.log ‖(hamiltonianInputChannel C h hh).sourceTMSVOutputPT n hn‖'],
 'OriginalHamiltonianExactEventSets':['{t : ℝ | 0 ≤ t ∧ Real.log ‖(hamiltonianInputChannel (C t) h hh).sourceTMSVOutputPT n hn‖=0}','{t : ℝ | 0 ≤ t ∧ (C t).IsEntanglementBreaking}'],
 'OriginalHamiltonianExtendedClocks':['physicalEventClock (fun t => Real.log ‖(hamiltonianInputChannel (C t) h hh).sourceTMSVOutputPT n hn‖=0)','physicalEventClock (fun t => (C t).IsEntanglementBreaking)'],
 'OriginalHamiltonianClockIndependence':['(h k : Mat2) (hh : h.PosDef) (hk : k.PosDef)','(hn : 0 < n) (hm : 0 < m)','hamiltonianInputChannel (C t) k hk'],
 'OriginalOffDiagonalHamiltonianRegression':['offDiagonalInputHamiltonian.PosDef','offDiagonalInputHamiltonian 0 1=1','Real.sqrt 3/2 ≤ 1','¬ 0 ≤ ((hamiltonianInputChannel (FockChannel.identity ℕ) offDiagonalInputHamiltonian']}}
PROOFS={
 'Mukanov/Gaussian/PositiveHamiltonian.lean':['(positiveNoiseLeft h)⁻¹','positive_noise_reconstruction','input_hamiltonian_canonical_congruence'],
 'Mukanov/Bosonic/HamiltonianPreparation.lean':['symplecticOneChannel','hamiltonian_preparation_moment_law','hamiltonian_preparation_normalization_inverse','quadratic_input_energy_identity_ground','hamiltonian_prepared_source_excitation'],
 'Mukanov/Bosonic/HamiltonianGroundState.lean':['normal_moment_number_sum','hamiltonian_preparation_energy','original_positive_hamiltonian_ground'],
 'Mukanov/Bosonic/HamiltonianGaussianOutput.lean':['hamiltonian_input_same_output','eb_iff_unitary_preparation','actual_gaussian_source_log_zero_iff_eb','original_positive_hamiltonian_budget_npt']}

def compact(s):return re.sub(r'\s+','',s)
def validate_literals(root):
    count=0
    for path,contracts in SPECS.items():
        code=lean_code((root/path).read_text())
        for name,clauses in contracts.items():
            m=re.search(r'^def '+name+r' : Prop :=(.*?)(?=\ntheorem )',code,re.M|re.S)
            if not m:raise ValueError('Independent original statement missing: '+name)
            text=compact(m[1])
            for clause in clauses:
                if compact(clause) not in text:raise ValueError('Original Hamiltonian scope weakened: '+name+' / '+clause)
            if name in {'OriginalAllRankHamiltonianSameSourceZero','OriginalAllRankHamiltonianSameSourcePositivePT'}:
                if any(t in text for t in ['HasJointMomentLaw','HasFockCovariance','HasFiniteFockEnergy','FiniteDimensional','0<Matrix.detPhi.X','0<Matrix.detPhi.Y']):
                    raise ValueError('An all-rank actual-output theorem acquired a domain/rank restriction')
            if 'DiagonalHamiltonianAssumption' in text or 'IsDiagonal' in text:
                raise ValueError('The original arbitrary positive h_S cannot be restricted to diagonal form')
            count+=1
    for path,tokens in PROOFS.items():
        code=lean_code((root/path).read_text())
        for token in tokens:
            if token not in code:raise ValueError('Required original construction missing: '+path+' / '+token)
    return count

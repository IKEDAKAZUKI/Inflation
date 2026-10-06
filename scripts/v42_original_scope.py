"""Literal original-output, signed-spectrum and separate-PT domain contracts."""
from pathlib import Path
import re
from audit_common import lean_code
SPECS={
'Mukanov/Paper/ReviewV42Spec.lean':{
'OriginalSignedGaussianWeyl':['∀ (nu : ℝ), 0 < nu','fockTrace (signedGaussianOperator nu * weyl xi)','Complex.exp ((-nu*‖xi‖^2/2 : ℝ):ℂ)'],
'OriginalSignedSubvacuum':['0 < nu → nu < 1/2','¬ 0 ≤ signedGaussianOperator nu','fockTraceNorm (signedGaussianOperator nu)=1/(2*nu)'],
'OriginalSignedCharacteristicUniqueness':['(nu : ℝ), 0 < nu','T.val=signedGaussianOperator nu'],
'OriginalSignedPairTensor':['0 < nu → 0 < mu','signedGaussianPair nu mu=fockTensorOperator (signedGaussianOperator nu) (signedGaussianOperator mu)'],
'OriginalSignedPairWeyl':['0 < nu → 0 < mu','fockTrace (signedGaussianPair nu mu*fockTensorOperator (weyl xi) (weyl zeta))'],
'OriginalDiagonalSignedPairIdentification':['T.val=signedGaussianPair nu mu','Real.log ‖T‖=max 0 (-Real.log (2*nu))+max 0 (-Real.log (2*mu))'],
'OriginalFiniteCutoffTraceNorm':['∀ T : FockTraceClass (ℕ × ℕ)','fockFiniteCompression (s ×ˢ s) T','atTop (𝓝 T)'],
'OriginalSeparatePTTracePairing':['(rho T : FockTraceClass (ℕ × ℕ))','HasReferencePartialTranspose rho.val T.val','∀ A B : FockOperator ℕ','boundedPairing (fockTensorOperator A (fockTranspose B)) rho'],
'OriginalSeparatePTWeyl':['(rho T : FockTraceClass (ℕ × ℕ))','jointWeylCharacteristic T xi zeta=jointWeylCharacteristic rho xi (referenceTransposeParameter zeta)'],
'OriginalSameChannelSourcePTCharacteristic':['(C.sourceTMSVOutputPT n hn)','jointWeylCharacteristic (C.sourceTMSVOutput n hn) xi (referenceTransposeParameter zeta)'],
'OriginalAllRankGaussianSourcePTCharacteristic':['ActualGaussianWeylLaw C X Y','(C.sourceTMSVOutputPT n hn)','oneCovarianceForm Y xi','oneWeylPullback X xi','referenceTransposeParameter zeta'],
'OriginalBoundedWeylRootSquare':['fockHSSquare (densityWeylSlope rho a t)=2*(1-(densityWeylCharacteristic rho (t • a)).re)/t^2'],
'OriginalWeylQuadraticDomainRecovery':['(B : TwoModeQuadratureIndex → ℝ)','(𝓝[≠] 0) (𝓝 (B i))) → HasFiniteFockEnergy rho.operator'],
'OriginalWeylRootGraphRecovery':['Summable (fun k : ℕ × ℕ => ‖CFC.sqrt rho.operator (quadratureProbe i k)‖^2)','∀ x : FockSpace (ℕ × ℕ)','HasQuadratureImage i (CFC.sqrt rho.operator x) y'],
'OriginalBoundedGaussianDomainTransport':['(rho sigma : FockDensity (ℕ × ℕ))','HasFiniteFockEnergy rho.operator →','densityWeylCharacteristic sigma a','HasFiniteFockEnergy sigma.operator']},
'Mukanov/Paper/ReviewV42OperationalSpec.lean':{
'OriginalAllRankMixedMomentLaw':['ActualGaussianWeylLaw C Phi.X Phi.Y → Phi.Physical →','(rho : FockDensity (ℕ × ℕ)) (he : HasFiniteFockEnergy rho.operator)','HasFiniteFockEnergy (channelOutputDensity C rho).operator ∧','HasFockCovariance (channelOutputDensity C rho).operator','channelMomentCovariance Phi.X Phi.Y (finiteEnergyCovariance rho he)'],
'OriginalAllRankIntrinsicMoments':['∃ ho : HasFiniteFockEnergy (channelOutputDensity C rho).operator','densityQuadratureMean (channelOutputDensity C rho) ho','finiteEnergyCovariance (channelOutputDensity C rho) ho'],
'OriginalAllRankWholeRootGraph':['∃ ho : HasFiniteFockEnergy (channelOutputDensity C rho).operator','IsFockHilbertSchmidt','∀ (i : TwoModeQuadratureIndex) (x : FockSpace (ℕ × ℕ))','HasQuadratureImage i (CFC.sqrt (channelOutputDensity C rho).operator x)'],
'OriginalAllRankMixedSpectralEnergy':['HasSum (fun p => fockEnergyWeight p*fockDiagonal (channelOutputDensity C rho).operator p)','(channelMomentMean Phi.X (densityQuadratureMean rho he) i)^2'],
'OriginalAllRankSourceMoments':['HasFiniteFockEnergy (C.sourceTMSVOutput n hn).val ∧','HasFockCovariance (C.sourceTMSVOutput n hn).val 0 (tmsvOutputCovariance Phi.toOneModeGaussianData n)'],
'OriginalAllRankSourceSpectralEnergy':['((p.1:ℝ)+(p.2:ℝ)+1)*fockDiagonal (C.sourceTMSVOutput n hn).val p','tmsvOutputCovariance Phi.toOneModeGaussianData n i i'],
'OriginalGeneralHamiltonianOutputMoments':['(h : Mat2) (hh : h.PosDef)','C.tensor ℕ (ofDensity (hamiltonianPreparedSource h hh n hn))','HasFockCovariance','hamiltonianInputGaussianData Phi h'],
'OriginalGeneralHamiltonianOutputEnergy':['HasSum','C.tensor ℕ (ofDensity (hamiltonianPreparedSource h hh n hn))','tmsvOutputCovariance (hamiltonianInputGaussianData Phi h).toOneModeGaussianData n i i'],
'OriginalDirectPTThreshold':['0 ≤ (C.sourceTMSVOutputPT n hn).val → Phi.toOneModeGaussianData.GaussianEBScalar'],
'OriginalPhysicalCovarianceAndRealReversal':['Matrix.PosDef (finiteEnergyCovariance rho he)','(referencePTCovariance (finiteEnergyCovariance rho he)).PosDef'],
'OriginalAllRankSourceRealPositive':['(tmsvOutputCovariance Phi.toOneModeGaussianData n).PosDef','(referencePTCovariance (tmsvOutputCovariance Phi.toOneModeGaussianData n)).PosDef'],
'OriginalHamiltonianSourceRealPositive':['(h : Mat2) (hh : h.PosDef)','(referencePTCovariance (tmsvOutputCovariance (hamiltonianInputGaussianData Phi h).toOneModeGaussianData n)).PosDef'],
'OriginalSameSourcePhysicalGeometry':['HasFiniteFockEnergy (C.sourceTMSVOutput n hn).val','fockUncertaintyMatrix (tmsvOutputCovariance Phi.toOneModeGaussianData n)','(referencePTCovariance (tmsvOutputCovariance Phi.toOneModeGaussianData n)).PosDef'],
'OriginalNonlocalCrossShearImplementer':['∀ r : ℝ, ∃ U : FockSpace (ℕ × ℕ) ≃ₗᵢ[ℂ] FockSpace (ℕ × ℕ)','jointWeyl a (U x)=U (jointWeyl (jointWeylPullback (crossShearMatrix r) a) x)'],
'OriginalConstructedSingularNoiseChannel':['ActualGaussianWeylLaw (singularNoiseChannel r) 1 (singularMomentumNoise r)','Matrix.det (singularMomentumNoise r)=0','singularMomentumNoise r ≠ 0'],
'OriginalSingularNoiseSameVacuumDilation':['(singularNoiseChannel r).map T','partialTrace (isometryPush (crossShearUnitary r).toLinearIsometry (densityInsertion numberVacuum T))'],
'OriginalConstructedBoundaryMixedMoments':['HasJointMomentLaw (FockChannel.identity ℕ) 1 0','HasJointMomentLaw sharpBoundaryChannel','HasJointMomentLaw (singularNoiseChannel 1)','HasJointMomentLaw vacuumResetBoundaryChannel','HasJointMomentLaw conjugatingBoundaryChannel'],
'OriginalNonzeroSingularNoiseNPTRegression':['singularMomentumNoise 1 ≠ 0','HasFiniteFockEnergy ((singularNoiseChannel 1).sourceTMSVOutput n hn).val','(referencePTCovariance (tmsvOutputCovariance (singularNoiseGaussianData 1).toOneModeGaussianData n)).PosDef','¬ 0 ≤ ((singularNoiseChannel 1).sourceTMSVOutputPT n hn).val']}}
PROOFS={
'Mukanov/Bosonic/WeylDomainFromBounds.lean':['quadrature_root_row_graph','finite_energy_of_weyl_quadratic_limits','density_weyl_slope_square'],
'Mukanov/Bosonic/IntrinsicWeylMoments.lean':['transported_density_finite_energy','joint_symmetric_matrix_of_quadratic_form','finite_energy_density_covariance'],
'Mukanov/Bosonic/AllRankGaussianMoments.lean':['C.tensor_weyl_action','gaussian_weyl_transport_actual_moments','actual_gaussian_all_rank_moment_law'],
'Mukanov/Bosonic/SignedGaussianCharacteristic.lean':['coherent_weight_integral','plane_gaussian_integral','signedGaussianOperator'],
'Mukanov/Bosonic/PartialTransposeCharacteristic.lean':['fock_square_compression_tendsto T','fock_square_compression_tendsto rho','reference_pt_tensor_pairing'],
'Mukanov/Bosonic/PhysicalCovariancePositive.lean':['complex_psd_zero_form_kernel','omega4_kernel_trivial','mixed_fock_quantum_uncertainty'],
'Mukanov/Bosonic/CrossShearImplementation.lean':['pairedShearUnitary','balancedMixUnitary','cross_shear_implements'],
'Mukanov/Bosonic/SingularNoiseDilation.lean':['preparedDilation (crossShearUnitary r) numberVacuum','prepared_dilation_weyl_law','singular_noise_actual_mixed_moments']}

def compact(s):return re.sub(r'\s+','',s)
def validate_literals(root):
    count=0
    for path,claims in SPECS.items():
        code=lean_code((root/path).read_text())
        for name,clauses in claims.items():
            m=re.search(r'^def '+name+r' : Prop :=(.*?)(?=\ntheorem )',code,re.M|re.S)
            if not m:raise ValueError('Independent original statement missing: '+name)
            text=compact(m[1])
            for clause in clauses:
                if compact(clause) not in text:raise ValueError('Original statement weakened: '+name+' / '+clause)
            if name.startswith('OriginalAllRank') or name.startswith('OriginalGeneralHamiltonian'):
                forbidden=['0<Matrix.detPhi.X','0<Matrix.detPhi.Y','Matrix.detPhi.X≠0','Matrix.detPhi.Y≠0',
                    'HasJointMomentLawCPhi.XPhi.Y→','(ho:HasFiniteFockEnergy(channelOutputDensityCrho).operator)',
                    'HasFiniteFockEnergy(C.sourceTMSVOutputnhn).val→','IsDiagonal']
                if any(x in text for x in forbidden):raise ValueError('An output domain or rank was assumed: '+name)
            if name in {'OriginalSeparatePTTracePairing','OriginalSeparatePTWeyl'}:
                if any(x in text for x in ['HasFiniteFockEnergy','HasFockCovariance','0≤T.val','0≤rho.val']):
                    raise ValueError('The separate trace-class PT domain was restricted')
            if name in {'OriginalAllRankSourceRealPositive','OriginalHamiltonianSourceRealPositive','OriginalPhysicalCovarianceAndRealReversal'}:
                if 'sourceTMSVOutputPT' in text or 'positivePTDensity' in text:
                    raise ValueError('Real covariance positivity was replaced by positive PT')
            if name in {'OriginalSignedGaussianWeyl','OriginalSignedPairWeyl','OriginalSignedCharacteristicUniqueness'}:
                if '1/2≤nu' in text or '1/2≤mu' in text:raise ValueError('Subvacuum signed branch was excluded')
            count+=1
    for path,tokens in PROOFS.items():
        code=lean_code((root/path).read_text())
        for token in tokens:
            if token not in code:raise ValueError('Required same-source construction missing: '+token)
    return count

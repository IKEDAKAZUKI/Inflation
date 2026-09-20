import Mukanov.QSI.TwoTimeGaussian
import Mukanov.Paper.ConcreteCompletion
import Mukanov.QSI.ShellDiffusion
import Mukanov.QSI.AccuracyClock

/-! Source-faithful worst-input, continuous-window stochastic accuracy.
The distances below use the infimum over all probability couplings. The
Bures expression is not used as a definition, and coincident times are allowed.
-/
namespace Mukanov
open MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.L2Operator

noncomputable def qsiSlowA (mu n V : ℝ) : ℝ :=
  (2*n+1)*‖qsiFastVector mu‖^2/V
noncomputable def qsiSlowB (mu a b c V : ℝ) : ℝ :=
  mu*qsiEigenDiffusion mu a b c 1 1/(-2*qsiLambdaFast mu*V)

/-- The genuine normalized one-time distance of the source laws. -/
noncomputable def qsiOneTimeDistance (mu a b c V t : ℝ)
    (d : EuclideanSpace ℝ Quad) (C : Mat2) : ℝ :=
  Real.sqrt ((wasserstein2Sq
    (qsiExactFieldLaw mu t d C (qsiDiffusionMatrix a b c))
    (qsiSlowFieldLaw mu t d C (qsiDiffusionMatrix a b c))).toReal / V)

/-- Observation arguments are u,v (not u and a time step). u=v is included. -/
noncomputable def qsiTwoTimeDistance (mu a b c V u v : ℝ)
    (d : EuclideanSpace ℝ Quad) (C : Mat2) : ℝ :=
  Real.sqrt ((wasserstein2Sq
    (qsiTwoTimeFieldLaw mu u (v-u) d C (qsiDiffusionMatrix a b c) 0)
    (qsiTwoTimeFieldLaw mu u (v-u) d C (qsiDiffusionMatrix a b c) 1)).toReal / (2*V))

/-- The square-root-of-ratio notation is exactly the source normalization. -/
theorem qsiOneTimeDistance_source_normalization (mu a b c t : ℝ) {V : ℝ}
    (hV : 0 < V) (d : EuclideanSpace ℝ Quad) (C : Mat2) :
    qsiOneTimeDistance mu a b c V t d C =
      Real.sqrt ((wasserstein2Sq
        (qsiExactFieldLaw mu t d C (qsiDiffusionMatrix a b c))
        (qsiSlowFieldLaw mu t d C (qsiDiffusionMatrix a b c))).toReal) / Real.sqrt V := by
  exact Real.sqrt_div ENNReal.toReal_nonneg _

theorem qsiTwoTimeDistance_source_normalization (mu a b c u v : ℝ) {V : ℝ}
    (hV : 0 < V) (d : EuclideanSpace ℝ Quad) (C : Mat2) :
    qsiTwoTimeDistance mu a b c V u v d C =
      Real.sqrt ((wasserstein2Sq
        (qsiTwoTimeFieldLaw mu u (v-u) d C (qsiDiffusionMatrix a b c) 0)
        (qsiTwoTimeFieldLaw mu u (v-u) d C (qsiDiffusionMatrix a b c) 1)).toReal) /
          Real.sqrt (2*V) := by
  exact Real.sqrt_div ENNReal.toReal_nonneg _

/-- Finiteness is proved before interpreting ENNReal.toReal as squared W2. -/
theorem qsiOneTime_transport_finite (mu a b c t : ℝ)
    (d : EuclideanSpace ℝ Quad) (C : Mat2) :
    wasserstein2Sq (qsiExactFieldLaw mu t d C (qsiDiffusionMatrix a b c))
      (qsiSlowFieldLaw mu t d C (qsiDiffusionMatrix a b c)) ≠ ⊤ := by
  unfold qsiExactFieldLaw qsiSlowFieldLaw
  exact wasserstein2Sq_ne_top IsGaussian.memLp_two_id IsGaussian.memLp_two_id

theorem qsiTwoTime_transport_finite (mu a b c u v : ℝ)
    (d : EuclideanSpace ℝ Quad) (C : Mat2) :
    wasserstein2Sq (qsiTwoTimeFieldLaw mu u (v-u) d C (qsiDiffusionMatrix a b c) 0)
      (qsiTwoTimeFieldLaw mu u (v-u) d C (qsiDiffusionMatrix a b c) 1) ≠ ⊤ := by
  unfold qsiTwoTimeFieldLaw
  exact wasserstein2Sq_ne_top IsGaussian.memLp_two_id IsGaussian.memLp_two_id

/-- Actual one-time law -> synchronous coupling -> the source exponential U_S. -/
theorem qsiOneTimeDistance_le_slowUpper {mu n t V : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (ht : 0 ≤ t) (hV : 0 < V)
    (a b c : ℝ) {d : EuclideanSpace ℝ Quad} {C : Mat2}
    (hin : QSIInputAdmissible n d C) (hD : (qsiDiffusionMatrix a b c).PosSemidef) :
    qsiOneTimeDistance mu a b c V t d C ≤
      qsiSlowUpper (qsiLambdaFast mu) (qsiSlowA mu n V) (qsiSlowB mu a b c V) t := by
  have hb := qsi_one_time_normalized_transport_upper mu a b c ht hV hin hD
  rw [qsiActualSlowUpperSq_eq hmu hl hV.ne'] at hb
  exact Real.sqrt_le_sqrt hb

/-- The source bivariate average bound follows from the actual four-coordinate
joint law, without any positive-definiteness assumption. -/
theorem qsiTwoTimeDistance_le_average {mu n u v V : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (hu : 0 ≤ u) (huv : u ≤ v) (hV : 0 < V)
    (a b c : ℝ) {d : EuclideanSpace ℝ Quad} {C : Mat2}
    (hin : QSIInputAdmissible n d C) (hD : (qsiDiffusionMatrix a b c).PosSemidef) :
    qsiTwoTimeDistance mu a b c V u v d C ≤
      Real.sqrt ((slowUpperSq (qsiLambdaFast mu) (qsiSlowA mu n V) (qsiSlowB mu a b c V) u +
        slowUpperSq (qsiLambdaFast mu) (qsiSlowA mu n V) (qsiSlowB mu a b c V) v)/2) := by
  have hb := qsi_two_time_normalized_transport_upper mu a b c hu (sub_nonneg.mpr huv) hV hin hD
  have ht : u+(v-u) = v := by ring
  rw [ht, qsiActualSlowUpperSq_eq hmu hl hV.ne', qsiActualSlowUpperSq_eq hmu hl hV.ne'] at hb
  exact Real.sqrt_le_sqrt hb

/-- Both source distances are bounded for every input and every real pair in
an entire suffix window. There is no temporal mesh or optimizer oracle. -/
theorem qsi_distances_le_endpoint {mu n N M u v V : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (hN : 0 ≤ N)
    (hNu : N ≤ u) (huv : u ≤ v) (hvM : v ≤ M) (hV : 0 < V)
    (a b c : ℝ) {d : EuclideanSpace ℝ Quad} {C : Mat2}
    (hin : QSIInputAdmissible n d C) (hD : (qsiDiffusionMatrix a b c).PosSemidef) :
    max (qsiOneTimeDistance mu a b c V u d C) (qsiTwoTimeDistance mu a b c V u v d C) ≤
      Real.sqrt (max
        (slowUpperSq (qsiLambdaFast mu) (qsiSlowA mu n V) (qsiSlowB mu a b c V) N)
        (slowUpperSq (qsiLambdaFast mu) (qsiSlowA mu n V) (qsiSlowB mu a b c V) M)) := by
  have hu0 := hN.trans hNu
  have huM := huv.trans hvM
  have hNM := hNu.trans huM
  have hlu := slowUpperSq_le_endpointMax (qsi_lambdaFast_neg hmu hl) hNM hNu huM
    (a := qsiSlowA mu n V) (b := qsiSlowB mu a b c V)
  have hlv := slowUpperSq_le_endpointMax (qsi_lambdaFast_neg hmu hl) hNM (hNu.trans huv) hvM
    (a := qsiSlowA mu n V) (b := qsiSlowB mu a b c V)
  apply max_le
  · exact (qsiOneTimeDistance_le_slowUpper hmu hl hu0 hV a b c hin hD).trans
      (Real.sqrt_le_sqrt hlu)
  · exact (qsiTwoTimeDistance_le_average hmu hl hu0 huv hV a b c hin hD).trans
      (Real.sqrt_le_sqrt (by linarith))

/-- Flattening the two source suprema, over G_n and N<=u<=v<=M, does not change
which values are optimized. No finite probe set replaces the whole input set. -/
def qsiDiscrepancyValues (mu n a b c V N M : ℝ) : Set ℝ :=
  {z | ∃ (d : EuclideanSpace ℝ Quad) (C : Mat2) (u v : ℝ),
    QSIInputAdmissible n d C ∧ N ≤ u ∧ u ≤ v ∧ v ≤ M ∧
      z = max (qsiOneTimeDistance mu a b c V u d C) (qsiTwoTimeDistance mu a b c V u v d C)}

noncomputable def qsiTrueDiscrepancy (mu n a b c V N M : ℝ) : ℝ :=
  sSup (qsiDiscrepancyValues mu n a b c V N M)

lemma qsiDiscrepancyValues_nonempty {mu n N M : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (hn : 0 ≤ n) (hNM : N ≤ M) (a b c V : ℝ) :
    (qsiDiscrepancyValues mu n a b c V N M).Nonempty := by
  refine ⟨_, qsiCoherentVector mu n, vacuumCovariance, N, N,
    qsiCoherentVector_admissible hmu hl hn, le_rfl, le_rfl, hNM, rfl⟩

lemma qsiDiscrepancyValues_bddAbove {mu n N M V : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (hN : 0 ≤ N) (hV : 0 < V)
    (a b c : ℝ) (hD : (qsiDiffusionMatrix a b c).PosSemidef) :
    BddAbove (qsiDiscrepancyValues mu n a b c V N M) := by
  refine ⟨Real.sqrt (max
    (slowUpperSq (qsiLambdaFast mu) (qsiSlowA mu n V) (qsiSlowB mu a b c V) N)
    (slowUpperSq (qsiLambdaFast mu) (qsiSlowA mu n V) (qsiSlowB mu a b c V) M)), ?_⟩
  rintro z ⟨d,C,u,v,hin,hNu,huv,hvM,rfl⟩
  exact qsi_distances_le_endpoint hmu hl hN hNu huv hvM hV a b c hin hD

/-- The genuine worst-input discrepancy is controlled by the source endpoint
maximum, with its stated continuous-time and singular-covariance generality. -/
theorem qsi_true_discrepancy_le_endpoint {mu n N M V : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (hn : 0 ≤ n) (hN : 0 ≤ N) (hNM : N ≤ M)
    (hV : 0 < V) (a b c : ℝ) (hD : (qsiDiffusionMatrix a b c).PosSemidef) :
    qsiTrueDiscrepancy mu n a b c V N M ≤
      Real.sqrt (max
        (slowUpperSq (qsiLambdaFast mu) (qsiSlowA mu n V) (qsiSlowB mu a b c V) N)
        (slowUpperSq (qsiLambdaFast mu) (qsiSlowA mu n V) (qsiSlowB mu a b c V) M)) := by
  apply csSup_le (qsiDiscrepancyValues_nonempty hmu hl hn hNM a b c V)
  rintro z ⟨d,C,u,v,hin,hNu,huv,hvM,rfl⟩
  exact qsi_distances_le_endpoint hmu hl hN hNu huv hvM hV a b c hin hD

/-- The source clock still certifies U_S, not a newly defined optimized clock. -/
noncomputable def qsiSourceAccuracyTime (mu n a b c V M eta : ℝ) : ENNReal :=
  qsiCertifiedAccuracyTime
    (qsiSlowUpper (qsiLambdaFast mu) (qsiSlowA mu n V) (qsiSlowB mu a b c V)) M eta

/-- Endpoint certificates imply both genuine worst-input accuracy and an
upper bound on the infimum-defined source onset. -/
theorem qsi_source_accuracy_from_endpoints {mu n N M V eta : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (hn : 0 ≤ n) (hN : N ∈ Icc 0 M)
    (hV : 0 < V) (he : 0 ≤ eta) (a b c : ℝ)
    (hD : (qsiDiffusionMatrix a b c).PosSemidef)
    (hleft : slowUpperSq (qsiLambdaFast mu) (qsiSlowA mu n V) (qsiSlowB mu a b c V) N ≤ eta^2)
    (hright : slowUpperSq (qsiLambdaFast mu) (qsiSlowA mu n V) (qsiSlowB mu a b c V) M ≤ eta^2) :
    qsiTrueDiscrepancy mu n a b c V N M ≤ eta ∧
      qsiSourceAccuracyTime mu n a b c V M eta ≤ ENNReal.ofReal N := by
  constructor
  · have h := (qsi_true_discrepancy_le_endpoint hmu hl hn hN.1 hN.2 hV a b c hD).trans
      (Real.sqrt_le_sqrt (max_le hleft hright))
    simpa only [Real.sqrt_sq he] using h
  · exact qsiCertifiedAccuracyTime_le
      (qsiSlowUpper_suffix_of_endpoints (qsi_lambdaFast_neg hmu hl) hN he hleft hright)

/-- The coherent witness is the mean bound for the actual source laws. -/
noncomputable def qsiCoherentLowerSq (mu n V t : ℝ) : ℝ :=
  2*n*‖qsiFastVector mu‖^2 * Real.exp (2*qsiLambdaFast mu*t) / V

theorem qsiCoherentLower_le_distance {mu n V : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (hn : 0 ≤ n) (hV : 0 < V) (a b c t : ℝ) :
    Real.sqrt (qsiCoherentLowerSq mu n V t) ≤
      qsiOneTimeDistance mu a b c V t (qsiCoherentVector mu n) vacuumCovariance := by
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (qsi_one_time_coherent_lower hmu hl hn t a b c) hV.le)

/-- A certified genuine coherent failure excludes every earlier suffix. The
critical link from actual laws to U_S is a proved theorem, not a hypothesis. -/
theorem qsi_source_accuracy_lower_from_coherent {mu n t M V eta : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (hn : 0 ≤ n) (ht : 0 ≤ t) (htM : t ≤ M)
    (hV : 0 < V) (he : 0 ≤ eta) (a b c : ℝ)
    (hD : (qsiDiffusionMatrix a b c).PosSemidef)
    (hfail : eta^2 < qsiCoherentLowerSq mu n V t) :
    ENNReal.ofReal t ≤ qsiSourceAccuracyTime mu n a b c V M eta := by
  have hlow := qsiCoherentLower_le_distance hmu hl hn hV a b c t
  have hs := Real.sq_sqrt ((sq_nonneg eta).trans hfail.le)
  have hstrict : eta < Real.sqrt (qsiCoherentLowerSq mu n V t) := by
    nlinarith [Real.sqrt_nonneg (qsiCoherentLowerSq mu n V t)]
  exact qsiCertifiedAccuracyTime_ge_of_true_failure
    (Dtrue := fun s => qsiOneTimeDistance mu a b c V s (qsiCoherentVector mu n) vacuumCovariance) htM
    (qsiOneTimeDistance_le_slowUpper hmu hl ht hV a b c
      (qsiCoherentVector_admissible hmu hl hn) hD) (hstrict.trans_le hlow)

/-- The same actual probe lower-bounds the full source worst-input discrepancy. -/
theorem qsi_true_discrepancy_coherent_lower {mu n N M t V : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (hn : 0 ≤ n) (hN : 0 ≤ N)
    (hNt : N ≤ t) (htM : t ≤ M) (hV : 0 < V) (a b c : ℝ)
    (hD : (qsiDiffusionMatrix a b c).PosSemidef) :
    Real.sqrt (qsiCoherentLowerSq mu n V t) ≤ qsiTrueDiscrepancy mu n a b c V N M := by
  have hmem : max
      (qsiOneTimeDistance mu a b c V t (qsiCoherentVector mu n) vacuumCovariance)
      (qsiTwoTimeDistance mu a b c V t t (qsiCoherentVector mu n) vacuumCovariance) ∈
      qsiDiscrepancyValues mu n a b c V N M :=
    ⟨qsiCoherentVector mu n, vacuumCovariance,t,t,
      qsiCoherentVector_admissible hmu hl hn,hNt,le_rfl,htM,rfl⟩
  exact (qsiCoherentLower_le_distance hmu hl hn hV a b c t).trans
    ((le_max_left _ _).trans (le_csSup (qsiDiscrepancyValues_bddAbove hmu hl hN hV a b c hD) hmem))

end Mukanov


namespace Mukanov
open MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder Matrix.Norms.L2Operator

/-- Microscopic quantum positivity gives the real diffusion cone needed by
the actual joint-law construction. No finite-time covariance is postulated. -/
theorem qsi_diffusion_real_posSemidef {a b c : ℝ}
    (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef) :
    (qsiDiffusionMatrix a b c).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (qsiDiffusionMatrix_isSymm a b c), ?_⟩
  intro x
  have h := hCP.dotProduct_mulVec_nonneg (fun i => (x i : ℂ))
  have hr := (Complex.nonneg_iff.mp h).1
  simpa [qsiInfinitesimalCP, complexify2, Mat2.omega, Mat2.ofEntries,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hr

/-- The source stationary normalization is strictly positive, derived from
finite-time CP, actual relaxation and stationary uncertainty. -/
theorem qsiStationaryFieldVariance_pos {mu a b c : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2)
    (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef) :
    0 < qsiStationaryFieldVariance mu a b c := by
  have hc := quantumCovariance_real_posSemidef (qsiStationary_uncertainty hmu hl hCP)
  have hd := qsi_stationary_det_strict hmu hl hCP
  have h0 := hc.diag_nonneg (i := (0 : Quad))
  have hs := (Matrix.isHermitian_iff_isSymm.mp hc.isHermitian).apply 0 1
  have hpos : 0 < qsiStationaryCovariance mu a b c 0 0 := by
    rw [Matrix.det_fin_two, hs] at hd
    by_contra hn
    have hz : qsiStationaryCovariance mu a b c 0 0 = 0 := le_antisymm (le_of_not_gt hn) h0
    rw [hz, zero_mul] at hd
    nlinarith [sq_nonneg (qsiStationaryCovariance mu a b c 0 1)]
  exact mul_pos hmu hpos

/-- No free normalization or covariance-positivity premise remains in this
source accuracy result. The inputs are microscopic diffusion and endpoint data. -/
theorem qsi_stationary_accuracy_from_endpoints {mu n N M eta a b c : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (hn : 0 ≤ n) (hN : N ∈ Icc 0 M) (he : 0 ≤ eta)
    (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef)
    (hleft : qsiActualSlowUpperSq mu n a b c (qsiStationaryFieldVariance mu a b c) N ≤ eta^2)
    (hright : qsiActualSlowUpperSq mu n a b c (qsiStationaryFieldVariance mu a b c) M ≤ eta^2) :
    qsiTrueDiscrepancy mu n a b c (qsiStationaryFieldVariance mu a b c) N M ≤ eta ∧
      qsiSourceAccuracyTime mu n a b c (qsiStationaryFieldVariance mu a b c) M eta ≤ ENNReal.ofReal N := by
  have hV := qsiStationaryFieldVariance_pos hmu hl hCP
  rw [qsiActualSlowUpperSq_eq hmu hl hV.ne'] at hleft hright
  exact qsi_source_accuracy_from_endpoints hmu hl hn hN hV he a b c
    (qsi_diffusion_real_posSemidef hCP) hleft hright

/-- Normalized complex shell modes connect the constructed probability law
and its accuracy certificate directly to the existing microscopic bridge.
The special-function proof of the displayed Wronskian is still a separate task. -/
theorem qsi_shell_accuracy_from_endpoints {mu n N M eta : ℝ} {phi pi : ℂ}
    (hmu : 0 < mu) (hl : mu < 3/2) (hn : 0 ≤ n) (hN : N ∈ Icc 0 M) (he : 0 ≤ eta)
    (hW : (star phi*pi).im^2 = (1/4 : ℝ))
    (hleft : qsiActualSlowUpperSq mu n (qsiShellQQ phi) (qsiShellQP phi pi) (qsiShellPP pi)
      (qsiStationaryFieldVariance mu (qsiShellQQ phi) (qsiShellQP phi pi) (qsiShellPP pi)) N ≤ eta^2)
    (hright : qsiActualSlowUpperSq mu n (qsiShellQQ phi) (qsiShellQP phi pi) (qsiShellPP pi)
      (qsiStationaryFieldVariance mu (qsiShellQQ phi) (qsiShellQP phi pi) (qsiShellPP pi)) M ≤ eta^2) :
    qsiTrueDiscrepancy mu n (qsiShellQQ phi) (qsiShellQP phi pi) (qsiShellPP pi)
      (qsiStationaryFieldVariance mu (qsiShellQQ phi) (qsiShellQP phi pi) (qsiShellPP pi)) N M ≤ eta ∧
    qsiSourceAccuracyTime mu n (qsiShellQQ phi) (qsiShellQP phi pi) (qsiShellPP pi)
      (qsiStationaryFieldVariance mu (qsiShellQQ phi) (qsiShellQP phi pi) (qsiShellPP pi)) M eta ≤
        ENNReal.ofReal N := by
  exact qsi_stationary_accuracy_from_endpoints hmu hl hn hN he (qsiShellDiffusion_cp hW.ge) hleft hright

/-- A strict positive fixed-time witness locates the actual Gaussian zero. -/
theorem qsiEBWitness_pos_iff_before {mu a b c T t : ℝ}
    (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef)
    (hT : 0 < T) (hz : qsiEBWitness mu a b c T = 0) (ht : 0 ≤ t) :
    0 < qsiEBWitness mu a b c t ↔ t < T := by
  have hm := qsiEBWitness_strictAntiOn (mu := mu) hCP
  constructor
  · intro hp
    by_contra hn
    have hb := hm.antitoneOn hT.le ht (le_of_not_gt hn)
    rw [hz] at hb
    linarith
  · intro hlt
    have hb := hm ht hT.le hlt
    rwa [hz] at hb

/-- A strict negative fixed-time witness lies after the same Gaussian zero. -/
theorem qsiEBWitness_neg_iff_after {mu a b c T t : ℝ}
    (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef)
    (hT : 0 < T) (hz : qsiEBWitness mu a b c T = 0) (ht : 0 ≤ t) :
    qsiEBWitness mu a b c t < 0 ↔ T < t := by
  have hm := qsiEBWitness_strictAntiOn (mu := mu) hCP
  constructor
  · intro hp
    by_contra hn
    have hb := hm.antitoneOn ht hT.le (le_of_not_gt hn)
    rw [hz] at hb
    linarith
  · intro hlt
    have hb := hm hT.le ht hlt
    rwa [hz] at hb

/-- The fixed-time reverse certificate refers to a true physical Gaussian
probe, and compares with an ENNReal onset that may equal infinity. -/
theorem qsi_fixed_reverse_certificate {mu n a b c t M eta : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (hn : 0 ≤ n) (ht : 0 ≤ t) (htM : t ≤ M)
    (he : 0 ≤ eta) (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef)
    (hw : qsiEBWitness mu a b c t < 0)
    (hfail : eta^2 < qsiCoherentLowerSq mu n (qsiStationaryFieldVariance mu a b c) t) :
    ∃ T > 0, qsiEBWitness mu a b c T = 0 ∧ T < t ∧
      ENNReal.ofReal t ≤ qsiSourceAccuracyTime mu n a b c (qsiStationaryFieldVariance mu a b c) M eta := by
  obtain ⟨T,hT,hz⟩ := qsi_gaussian_threshold_crossing hmu hl hCP
  refine ⟨T,hT,hz,(qsiEBWitness_neg_iff_after hCP hT hz ht).mp hw,?_⟩
  exact qsi_source_accuracy_lower_from_coherent hmu hl hn ht htM
    (qsiStationaryFieldVariance_pos hmu hl hCP) he a b c (qsi_diffusion_real_posSemidef hCP) hfail

/-- The four interval obligations proposed by review v12. This is an explicit
input contract, not an inhabited certificate and not a numerical proof.
The physical mu is fixed at 1/5; sigma enters only through the as-yet-to-be-
certified Hankel diffusion a,b,c. -/
structure QSIReviewFixedTimeBounds (a b c : ℝ) : Prop where
  microscopicCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef
  decreasing : qsiSlowB (1/5) a b c (qsiStationaryFieldVariance (1/5) a b c) ≤
    qsiSlowA (1/5) 1 (qsiStationaryFieldVariance (1/5) a b c)
  forwardUpper : qsiActualSlowUpperSq (1/5) 1 a b c
    (qsiStationaryFieldVariance (1/5) a b c) (1/10) ≤ (3/4)*(1/1000000)
  forwardWitness : (29/10 : ℝ) ≤ qsiEBWitness (1/5) a b c (1/10)
  reverseWitness : qsiEBWitness (1/5) a b c (3/10) ≤ -(2/5)
  reverseLower : (7/5)*(1/1000000) ≤
    qsiCoherentLowerSq (1/5) 10 (qsiStationaryFieldVariance (1/5) a b c) (3/10)

/-- Explicit rational certificate composition for the original source
clocks. No witness is evaluated at an unknown root. This theorem is conditional
on QSIReviewFixedTimeBounds; its existence for the Hankel benchmark is NOT asserted. -/
theorem qsi_review_fixed_time_orderings {a b c : ℝ} (h : QSIReviewFixedTimeBounds a b c) :
    ∃ T > 0, qsiEBWitness (1/5) a b c T = 0 ∧
      qsiSourceAccuracyTime (1/5) 1 a b c (qsiStationaryFieldVariance (1/5) a b c) 15 (1/1000) ≤
        ENNReal.ofReal (1/10 : ℝ) ∧ (1/10 : ℝ) < T ∧ T < (3/10 : ℝ) ∧
      ENNReal.ofReal (3/10 : ℝ) ≤
        qsiSourceAccuracyTime (1/5) 10 a b c (qsiStationaryFieldVariance (1/5) a b c) 15 (1/1000) := by
  have hm : (0:ℝ) < 1/5 := by norm_num
  have hl : (1/5:ℝ) < 3/2 := by norm_num
  have hV := qsiStationaryFieldVariance_pos hm hl h.microscopicCP
  have hleft : qsiActualSlowUpperSq (1/5) 1 a b c
      (qsiStationaryFieldVariance (1/5) a b c) (1/10) ≤ (1/1000 : ℝ)^2 := by
    linarith [h.forwardUpper]
  have hright : qsiActualSlowUpperSq (1/5) 1 a b c
      (qsiStationaryFieldVariance (1/5) a b c) 15 ≤ (1/1000 : ℝ)^2 := by
    rw [qsiActualSlowUpperSq_eq hm hl hV.ne'] at hleft ⊢
    have hexp : Real.exp (2*qsiLambdaFast (1/5)*15) ≤
        Real.exp (2*qsiLambdaFast (1/5)*(1/10)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [qsi_lambdaFast_neg hm hl]
    have hp := mul_le_mul_of_nonneg_left hexp (sub_nonneg.mpr h.decreasing)
    dsimp [qsiSlowA, qsiSlowB] at hp
    unfold slowUpperSq at hleft ⊢
    linarith
  have hforward := (qsi_stationary_accuracy_from_endpoints hm hl (by norm_num)
    (by constructor <;> norm_num) (by norm_num) h.microscopicCP hleft hright).2
  obtain ⟨T,hT,hz⟩ := qsi_gaussian_threshold_crossing hm hl h.microscopicCP
  refine ⟨T,hT,hz,hforward,?_,?_,?_⟩
  · apply (qsiEBWitness_pos_iff_before h.microscopicCP hT hz (by norm_num)).mp
    linarith [h.forwardWitness]
  · apply (qsiEBWitness_neg_iff_after h.microscopicCP hT hz (by norm_num)).mp
    linarith [h.reverseWitness]
  · exact qsi_source_accuracy_lower_from_coherent hm hl (by norm_num) (by norm_num)
      (by norm_num) hV (by norm_num) a b c (qsi_diffusion_real_posSemidef h.microscopicCP)
      (by linarith [h.reverseLower])

end Mukanov

namespace Mukanov
open Set
open scoped ComplexOrder Matrix.Norms.L2Operator

/-- The manuscript's continuous supremum equals the actual endpoint value,
not merely an endpoint upper estimate. No grid or attained true-error maximum
is assumed. The square root also covers the constant coefficient case. -/
theorem qsiSlowUpper_sup_eq_endpoint {lam a b N M : ℝ}
    (hlam : lam < 0) (hNM : N ≤ M) :
    sSup (qsiSlowUpper lam a b '' Icc N M) =
      Real.sqrt (max (slowUpperSq lam a b N) (slowUpperSq lam a b M)) := by
  have hb : BddAbove (qsiSlowUpper lam a b '' Icc N M) :=
    isCompact_Icc.bddAbove_image (qsiSlowUpper_continuous lam a b).continuousOn
  have hn : (qsiSlowUpper lam a b '' Icc N M).Nonempty :=
    ⟨_,N,⟨le_rfl,hNM⟩,rfl⟩
  apply le_antisymm
  · apply csSup_le hn
    rintro x ⟨t,ht,rfl⟩
    exact Real.sqrt_le_sqrt (slowUpperSq_le_endpointMax hlam hNM ht.1 ht.2)
  · rcases le_total (slowUpperSq lam a b N) (slowUpperSq lam a b M) with h | h
    · rw [max_eq_right h]
      exact le_csSup hb ⟨M,⟨hNM,le_rfl⟩,rfl⟩
    · rw [max_eq_left h]
      exact le_csSup hb ⟨N,⟨le_rfl,hNM⟩,rfl⟩

/-- The two genuine source suprema satisfy Delta_S <= barDelta_S with the
paper's definitions, including all Gaussian energy inputs and u=v. -/
theorem qsi_true_discrepancy_le_source_sup {mu n N M a b c : ℝ}
    (hmu : 0 < mu) (hl : mu < 3/2) (hn : 0 ≤ n) (hN : 0 ≤ N) (hNM : N ≤ M)
    (hCP : (qsiInfinitesimalCP (qsiDiffusionMatrix a b c)).PosSemidef) :
    qsiTrueDiscrepancy mu n a b c (qsiStationaryFieldVariance mu a b c) N M ≤
      sSup (qsiSlowUpper (qsiLambdaFast mu)
        (qsiSlowA mu n (qsiStationaryFieldVariance mu a b c))
        (qsiSlowB mu a b c (qsiStationaryFieldVariance mu a b c)) '' Icc N M) := by
  rw [qsiSlowUpper_sup_eq_endpoint (qsi_lambdaFast_neg hmu hl) hNM]
  exact qsi_true_discrepancy_le_endpoint hmu hl hn hN hNM
    (qsiStationaryFieldVariance_pos hmu hl hCP) a b c (qsi_diffusion_real_posSemidef hCP)

end Mukanov

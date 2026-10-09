import Mukanov.FiniteTurn.CPDivisibility

namespace Mukanov

/-- Exact response-determinant law in Proposition 8. -/
noncomputable def qsiResponseDet (N : ℝ) : ℝ := Real.exp (-3 * N)

/-- `det X(N)=exp(-3N)>0`. -/
theorem qsi_response_det_pos (N : ℝ) : 0 < qsiResponseDet N := by
  exact Real.exp_pos _

/-- Multiplicativity of the response determinant under semigroup time
addition. -/
theorem qsi_response_det_add (N h : ℝ) :
    qsiResponseDet (N + h) = qsiResponseDet h * qsiResponseDet N := by
  unfold qsiResponseDet
  rw [show -3 * (N + h) = (-3 * h) + (-3 * N) by ring]
  rw [Real.exp_add]

/-- Abstract QSI patch-channel semigroup data. -/
structure QSISemigroup (C : ChannelCalculus) where
  patch : ℝ → C.Channel
  semigroup : ∀ N h, patch (N + h) = C.comp (patch h) (patch N)
  cptp : ∀ N, 0 ≤ N → C.IsCPTP (patch N)

/-- Corollary 1: once a QSI patch channel becomes EB, all later channels are
EB. -/
theorem qsi_eb_persistence
    (C : ChannelCalculus)
    (S : QSISemigroup C)
    {N h : ℝ}
    (_hN : 0 ≤ N)
    (hh : 0 ≤ h)
    (hEB : C.IsEB (S.patch N)) :
    C.IsEB (S.patch (N + h)) := by
  rw [S.semigroup]
  exact C.eb_postprocess hEB (S.cptp h hh)

end Mukanov

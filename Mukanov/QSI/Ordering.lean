import Mathlib

namespace Mukanov

inductive OrderingClass where
  | reductionFirst
  | ebFirst
  | simultaneous
  deriving DecidableEq, Repr

/-- Exact classifier for the relative ordering of stochastic-accuracy and EB
times. -/
noncomputable def classifyOrdering (Nacc NEB : ℝ) : OrderingClass :=
  if Nacc < NEB then .reductionFirst
  else if NEB < Nacc then .ebFirst
  else .simultaneous

@[simp] theorem classify_reductionFirst {Nacc NEB : ℝ} (h : Nacc < NEB) :
    classifyOrdering Nacc NEB = .reductionFirst := by
  simp [classifyOrdering, h]

@[simp] theorem classify_ebFirst {Nacc NEB : ℝ} (h : NEB < Nacc) :
    classifyOrdering Nacc NEB = .ebFirst := by
  simp [classifyOrdering, h, not_lt.mpr (le_of_lt h)]

/-- Strict time orderings are stable under perturbations smaller than half
of the ordering gap.  This is the elementary quantitative core behind
Corollary 3's open-ordering statement. -/
theorem reductionFirst_stable_under_gap
    {a b a' b' : ℝ}
    (_h : a < b)
    (ha : |a' - a| < (b - a) / 2)
    (hb : |b' - b| < (b - a) / 2) :
    a' < b' := by
  have hpa : a' - a < (b - a) / 2 :=
    lt_of_le_of_lt (le_abs_self (a' - a)) ha
  have hpb : b - b' < (b - a) / 2 := by
    have htemp := lt_of_le_of_lt (neg_le_abs (b' - b)) hb
    nlinarith
  nlinarith

end Mukanov

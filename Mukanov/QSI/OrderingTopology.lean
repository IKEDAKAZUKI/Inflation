import Mathlib

namespace Mukanov

/-- Topological core of Corollary 3: for continuous accuracy and EB times,
the strict reduction-first parameter region is open. -/
theorem reductionFirst_region_open
    {α : Type*} [TopologicalSpace α]
    (Nacc NEB : α → ℝ)
    (hacc : Continuous Nacc)
    (heb : Continuous NEB) :
    IsOpen {p | Nacc p < NEB p} :=
  isOpen_lt hacc heb

/-- The strict EB-first parameter region is open for the same reason. -/
theorem ebFirst_region_open
    {α : Type*} [TopologicalSpace α]
    (Nacc NEB : α → ℝ)
    (hacc : Continuous Nacc)
    (heb : Continuous NEB) :
    IsOpen {p | NEB p < Nacc p} :=
  isOpen_lt heb hacc

end Mukanov

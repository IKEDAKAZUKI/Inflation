import Mathlib

namespace Inflation

open Filter
open scoped Topology

/-- Generic topological core of Theorem 3: two preparation subsequences
escaping to the ultraviolet with distinct response limits rule out a common
ultraviolet response limit. -/
theorem no_common_limit_of_two_subsequences
    {f : ℝ → ℝ}
    {s0 s1 : ℕ → ℝ}
    {L0 L1 : ℝ}
    (hs0 : Tendsto s0 atTop atTop)
    (hs1 : Tendsto s1 atTop atTop)
    (h0 : Tendsto (fun j => f (s0 j)) atTop (𝓝 L0))
    (h1 : Tendsto (fun j => f (s1 j)) atTop (𝓝 L1))
    (hne : L0 ≠ L1) :
    ¬ ∃ L, Tendsto f atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hL0 : Tendsto (fun j => f (s0 j)) atTop (𝓝 L) := hL.comp hs0
  have hL1 : Tendsto (fun j => f (s1 j)) atTop (𝓝 L) := hL.comp hs1
  have e0 : L0 = L := tendsto_nhds_unique h0 hL0
  have e1 : L1 = L := tendsto_nhds_unique h1 hL1
  exact hne (e0.trans e1.symm)

/-- If a state observable has the same limit along both ultraviolet
subsequences while the response has distinct limits, state convergence does
not force response convergence. -/
theorem state_limit_with_response_nonlimit
    {state response : ℝ → ℝ}
    {s0 s1 : ℕ → ℝ}
    {σ L0 L1 : ℝ}
    (hs0 : Tendsto s0 atTop atTop)
    (hs1 : Tendsto s1 atTop atTop)
    (hstate0 : Tendsto (fun j => state (s0 j)) atTop (𝓝 σ))
    (hstate1 : Tendsto (fun j => state (s1 j)) atTop (𝓝 σ))
    (hresp0 : Tendsto (fun j => response (s0 j)) atTop (𝓝 L0))
    (hresp1 : Tendsto (fun j => response (s1 j)) atTop (𝓝 L1))
    (hne : L0 ≠ L1) :
    (Tendsto (fun j => state (s0 j)) atTop (𝓝 σ) ∧
     Tendsto (fun j => state (s1 j)) atTop (𝓝 σ)) ∧
      ¬ ∃ L, Tendsto response atTop (𝓝 L) := by
  refine ⟨⟨hstate0, hstate1⟩, ?_⟩
  exact no_common_limit_of_two_subsequences hs0 hs1 hresp0 hresp1 hne

end Inflation

import Mathlib

namespace Inflation

/-- Quadrature index, ordered as `(q,p)`. -/
abbrev Quad := Fin 2

/-- Mode index, ordered as `(system, environment)`. -/
abbrev Mode := Fin 2

/-- Phase-space ordering `(q_ζ,p_ζ,q_s,p_s)` for curvature and entropy. -/
abbrev Phase := Mode × Quad

/-- Mathlib-native one-mode real matrix. -/
abbrev Mat2 := Matrix Quad Quad ℝ

/-- Mathlib-native two-mode real matrix in the manuscript ordering. -/
abbrev Mat4 := Matrix Phase Phase ℝ

end Inflation

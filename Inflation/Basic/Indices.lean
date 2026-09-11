import Mathlib

namespace Inflation

/-- Quadrature index, ordered as `(q,p)`. -/
abbrev Quad := Fin 2

/-- Mode index, ordered as `(system, environment)`. -/
abbrev Mode := Fin 2

/-- Paper phase-space ordering `(q_S,p_S,q_E,p_E)`. -/
abbrev Phase := Mode × Quad

abbrev Mat2 := Matrix Quad Quad ℝ
abbrev Mat4 := Matrix Phase Phase ℝ

end Inflation

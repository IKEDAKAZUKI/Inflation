import Inflation.Symplectic.Omega

namespace Inflation.Symplectic

open Inflation Matrix

structure SymplecticBlocks where
  S : Mat4
  hS : IsSymplectic S

namespace SymplecticBlocks

def A (b : SymplecticBlocks) : Mat2 := Inflation.systemBlock b.S
def B (b : SymplecticBlocks) : Mat2 := Inflation.environmentBlock b.S

end SymplecticBlocks

/-- One-mode response identity, with no invertibility assumption on `X`. -/
theorem det_response_identity (X : Mat2) :
    X * omega2 * X.transpose = (X.det) • omega2 :=
  mul_omega_mul_transpose X

end Inflation.Symplectic

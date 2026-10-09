import Inflation.Symplectic.Omega

namespace Inflation

/-- Assemble a paper-order two-mode matrix from 2x2 mode blocks. -/
def fromBlocks (A B C D : Mat2) : Mat4 := fun i j =>
  if i.1 = 0 then
    if j.1 = 0 then A i.2 j.2 else B i.2 j.2
  else
    if j.1 = 0 then C i.2 j.2 else D i.2 j.2

def block11 (M : Mat4) : Mat2 := fun i j => M (0, i) (0, j)
def block12 (M : Mat4) : Mat2 := fun i j => M (0, i) (1, j)
def block21 (M : Mat4) : Mat2 := fun i j => M (1, i) (0, j)
def block22 (M : Mat4) : Mat2 := fun i j => M (1, i) (1, j)

@[simp] theorem block11_fromBlocks (A B C D : Mat2) :
    block11 (fromBlocks A B C D) = A := by
  ext i j
  simp [block11, fromBlocks]

@[simp] theorem block12_fromBlocks (A B C D : Mat2) :
    block12 (fromBlocks A B C D) = B := by
  ext i j
  simp [block12, fromBlocks]

@[simp] theorem block21_fromBlocks (A B C D : Mat2) :
    block21 (fromBlocks A B C D) = C := by
  ext i j
  simp [block21, fromBlocks]

@[simp] theorem block22_fromBlocks (A B C D : Mat2) :
    block22 (fromBlocks A B C D) = D := by
  ext i j
  simp [block22, fromBlocks]

end Inflation

namespace Inflation

/-- Top-left block of a product. -/
theorem block11_mul (M N : Mat4) :
    block11 (M * N) = block11 M * block11 N + block12 M * block21 N := by
  ext i j
  simp [block11, block12, block21, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two]

/-- Top-right block of a product. -/
theorem block12_mul (M N : Mat4) :
    block12 (M * N) = block11 M * block12 N + block12 M * block22 N := by
  ext i j
  simp [block11, block12, block22, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two]

@[simp] theorem block11_transpose (M : Mat4) :
    block11 M.transpose = (block11 M).transpose := by rfl

@[simp] theorem block12_transpose (M : Mat4) :
    block12 M.transpose = (block21 M).transpose := by rfl

@[simp] theorem block21_transpose (M : Mat4) :
    block21 M.transpose = (block12 M).transpose := by rfl

@[simp] theorem block22_transpose (M : Mat4) :
    block22 M.transpose = (block22 M).transpose := by rfl

end Inflation

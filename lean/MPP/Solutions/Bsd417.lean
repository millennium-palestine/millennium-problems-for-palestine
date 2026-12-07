import Mathlib

namespace MPP.Solutions.Bsd417

theorem main : ∀ a b : ZMod 7, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → ∃ y : ZMod 7,
    Matrix.det !![(a ^ 3 + 3 * b ^ 2) + (0) * y, (3 * a ^ 2 * b) + (1) * y, (3 * a * b ^ 2) + (0) * y;
    (6 * a * b) + (0) * y, (a ^ 3 + 3 * b ^ 2) + (0) * y, (3 * a ^ 2 * b) + (1) * y;
    (3 * a ^ 2) + (0) * y, (6 * a * b) + (0) * y, (a ^ 3 + 3 * b ^ 2) + (0) * y] ≠ 0 := by
  decide +kernel

end MPP.Solutions.Bsd417

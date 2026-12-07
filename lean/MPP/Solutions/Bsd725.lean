import Mathlib

namespace MPP.Solutions.Bsd725

theorem main : ∀ (p : ℕ) [Fact p.Prime] (u y : ZMod p), u ≠ 0 →
    quadraticChar (ZMod p) (u ^ 6 * y) = quadraticChar (ZMod p) y := by
  intro p _ u y hu
  have h3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
  have h6 : quadraticChar (ZMod p) (u ^ 6) = 1 := by
    have e : u ^ 6 = (u ^ 3) ^ 2 := by ring
    rw [e]
    exact quadraticChar_sq_one' h3
  rw [map_mul, h6, one_mul]

end MPP.Solutions.Bsd725

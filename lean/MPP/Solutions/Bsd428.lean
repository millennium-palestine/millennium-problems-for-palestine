import Mathlib

namespace MPP.Solutions.Bsd428

theorem main : letI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    ∀ a b : ZMod 7, (∑ x : ZMod 7, quadraticChar (ZMod 7) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (7 : ℤ) := by
  decide +kernel

end MPP.Solutions.Bsd428

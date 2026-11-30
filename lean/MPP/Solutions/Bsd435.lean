import Mathlib

namespace MPP.Solutions.Bsd435

theorem main :
    letI : Fact (Nat.Prime 31) := ⟨by norm_num⟩
      ∀ a b : ZMod 31, (∑ x : ZMod 31, quadraticChar (ZMod 31) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (31 : ℤ) := by
  decide +kernel

end MPP.Solutions.Bsd435

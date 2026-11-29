import Mathlib

namespace MPP.Solutions.Bsd429

theorem main :
    letI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
      ∀ a b : ZMod 11, (∑ x : ZMod 11, quadraticChar (ZMod 11) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (11 : ℤ) := by
  decide +kernel

end MPP.Solutions.Bsd429

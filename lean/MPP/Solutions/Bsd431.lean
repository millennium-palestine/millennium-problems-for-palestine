import Mathlib

namespace MPP.Solutions.Bsd431

theorem main :
    letI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
      ∀ a b : ZMod 17, (∑ x : ZMod 17, quadraticChar (ZMod 17) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (17 : ℤ) := by
  decide +kernel

end MPP.Solutions.Bsd431

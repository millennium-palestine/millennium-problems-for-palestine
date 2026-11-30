import Mathlib

namespace MPP.Solutions.Bsd434

theorem main :
    letI : Fact (Nat.Prime 29) := ⟨by norm_num⟩
      ∀ a b : ZMod 29, (∑ x : ZMod 29, quadraticChar (ZMod 29) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (29 : ℤ) := by
  decide +kernel

end MPP.Solutions.Bsd434

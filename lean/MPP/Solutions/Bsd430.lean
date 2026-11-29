import Mathlib

namespace MPP.Solutions.Bsd430

theorem main :
    letI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
      ∀ a b : ZMod 13, (∑ x : ZMod 13, quadraticChar (ZMod 13) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (13 : ℤ) := by
  decide +kernel

end MPP.Solutions.Bsd430

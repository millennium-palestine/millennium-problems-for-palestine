import Mathlib

namespace MPP.Solutions.Bsd432

theorem main :
    letI : Fact (Nat.Prime 19) := ⟨by norm_num⟩
      ∀ a b : ZMod 19, (∑ x : ZMod 19, quadraticChar (ZMod 19) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (19 : ℤ) := by
  decide +kernel

end MPP.Solutions.Bsd432

import Mathlib

namespace MPP.Solutions.Bsd427

theorem main : letI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    ∀ a b : ZMod 5, (∑ x : ZMod 5, quadraticChar (ZMod 5) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (5 : ℤ) := by
  decide +kernel

end MPP.Solutions.Bsd427

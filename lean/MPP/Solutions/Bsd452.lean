import Mathlib

namespace MPP.Solutions.Bsd452

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem main :
    letI : Fact (Nat.Prime 79) := ⟨by norm_num⟩
      ∀ a b : ZMod 79, (∑ x : ZMod 79, quadraticChar (ZMod 79) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (79 : ℤ) := by
  haveI hp : Fact (Nat.Prime 79) := ⟨by norm_num⟩
  have key : ∀ y : ZMod 79, quadraticChar (ZMod 79) y =
      ([0, 1, 1, -1, 1, 1, -1, -1, 1, 1, 1, 1, -1, 1, -1, -1, 1, -1, 1, 1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, 1, -1, -1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, 1, -1, -1, -1, -1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, -1, -1, 1, 1, -1, -1, 1, -1, -1] : List ℤ).getD y.val 0 := by
    intro y
    fin_cases y <;> rfl
  simp only [key]
  decide +kernel

end MPP.Solutions.Bsd452

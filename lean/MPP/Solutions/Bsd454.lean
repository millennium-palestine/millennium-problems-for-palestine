import Mathlib

namespace MPP.Solutions.Bsd454

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem main :
    letI : Fact (Nat.Prime 89) := ⟨by norm_num⟩
      ∀ a b : ZMod 89, (∑ x : ZMod 89, quadraticChar (ZMod 89) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (89 : ℤ) := by
  haveI hp : Fact (Nat.Prime 89) := ⟨by norm_num⟩
  have key : ∀ y : ZMod 89, quadraticChar (ZMod 89) y =
      ([0, 1, 1, -1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1, 1, -1, 1, 1, 1, -1, -1, 1, -1, -1, -1, -1, -1, -1, 1, -1, 1, -1, 1, -1, -1, 1, 1, -1, 1, -1, 1, 1, -1, 1, -1, 1, 1, -1, -1, 1, -1, 1, -1, 1, -1, -1, -1, -1, -1, -1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1, -1, -1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1] : List ℤ).getD y.val 0 := by
    intro y
    fin_cases y <;> rfl
  simp only [key]
  decide +kernel

end MPP.Solutions.Bsd454

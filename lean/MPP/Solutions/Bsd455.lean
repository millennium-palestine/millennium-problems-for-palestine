import Mathlib

namespace MPP.Solutions.Bsd455

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem main :
    letI : Fact (Nat.Prime 97) := ⟨by norm_num⟩
      ∀ a b : ZMod 97, (∑ x : ZMod 97, quadraticChar (ZMod 97) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (97 : ℤ) := by
  haveI hp : Fact (Nat.Prime 97) := ⟨by norm_num⟩
  have key : ∀ y : ZMod 97, quadraticChar (ZMod 97) y =
      ([0, 1, 1, 1, 1, -1, 1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1, -1, 1, -1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1, 1, -1, -1, -1, -1, -1, -1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1, -1, -1, -1, -1, -1, 1, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1, 1, -1, 1, -1, 1, 1, 1, 1] : List ℤ).getD y.val 0 := by
    intro y
    fin_cases y <;> rfl
  simp only [key]
  decide +kernel

end MPP.Solutions.Bsd455

import Mathlib

namespace MPP.Solutions.Bsd453

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem main :
    letI : Fact (Nat.Prime 83) := ⟨by norm_num⟩
      ∀ a b : ZMod 83, (∑ x : ZMod 83, quadraticChar (ZMod 83) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (83 : ℤ) := by
  haveI hp : Fact (Nat.Prime 83) := ⟨by norm_num⟩
  have key : ∀ y : ZMod 83, quadraticChar (ZMod 83) y =
      ([0, 1, -1, 1, 1, -1, -1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, 1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1, 1, -1, 1, -1, -1, 1, 1, 1, -1, 1, 1, -1, -1, 1, -1, -1, -1, 1, 1, -1, 1, -1, -1, -1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, -1, -1, 1, 1, 1, -1, -1, -1, -1, 1, -1, 1, 1, -1, -1, 1, -1] : List ℤ).getD y.val 0 := by
    intro y
    fin_cases y <;> rfl
  simp only [key]
  decide +kernel

end MPP.Solutions.Bsd453

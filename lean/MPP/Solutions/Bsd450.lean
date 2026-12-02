import Mathlib

namespace MPP.Solutions.Bsd450

theorem main :
    letI : Fact (Nat.Prime 71) := ⟨by norm_num⟩
      ∀ a b : ZMod 71, (∑ x : ZMod 71, quadraticChar (ZMod 71) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (71 : ℤ) := by
  haveI hp : Fact (Nat.Prime 71) := ⟨by norm_num⟩
  have key : ∀ y : ZMod 71, quadraticChar (ZMod 71) y =
      ([0, 1, 1, 1, 1, 1, 1, -1, 1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1, 1, 1, -1, -1, -1, 1, 1, -1, 1, -1, 1, 1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1, -1, -1, 1, -1, 1, -1, -1, 1, 1, 1, -1, -1, -1, 1, -1, -1, 1, 1, -1, 1, -1, -1, -1, 1, -1, -1, -1, -1, -1, -1] : List ℤ).getD y.val 0 := by
    intro y
    fin_cases y <;> rfl
  simp only [key]
  decide +kernel

end MPP.Solutions.Bsd450

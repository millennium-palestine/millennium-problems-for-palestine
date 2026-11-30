import Mathlib

namespace MPP.Solutions.Bsd437

theorem main :
    letI : Fact (Nat.Prime 41) := ⟨by norm_num⟩
      ∀ a b : ZMod 41, (∑ x : ZMod 41, quadraticChar (ZMod 41) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (41 : ℤ) := by
  haveI hp : Fact (Nat.Prime 41) := ⟨by norm_num⟩
  have key : ∀ y : ZMod 41, quadraticChar (ZMod 41) y =
      ([0, 1, 1, -1, 1, 1, -1, -1, 1, 1, 1, -1, -1, -1, -1, -1, 1, -1, 1, -1, 1, 1, -1, 1, -1, 1, -1, -1, -1, -1, -1, 1, 1, 1, -1, -1, 1, 1, -1, 1, 1] : List ℤ).getD y.val 0 := by
    intro y
    fin_cases y <;> rfl
  simp only [key]
  decide +kernel

end MPP.Solutions.Bsd437

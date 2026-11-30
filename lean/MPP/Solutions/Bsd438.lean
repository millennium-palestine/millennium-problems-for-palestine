import Mathlib

namespace MPP.Solutions.Bsd438

theorem main :
    letI : Fact (Nat.Prime 43) := ⟨by norm_num⟩
      ∀ a b : ZMod 43, (∑ x : ZMod 43, quadraticChar (ZMod 43) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (43 : ℤ) := by
  haveI hp : Fact (Nat.Prime 43) := ⟨by norm_num⟩
  have key : ∀ y : ZMod 43, quadraticChar (ZMod 43) y =
      ([0, 1, -1, -1, 1, -1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1, 1, 1, -1, -1, -1, 1, -1, 1, 1, 1, -1, -1, -1, -1, -1, 1, -1, -1, -1, 1, 1, -1, 1, -1, 1, 1, -1] : List ℤ).getD y.val 0 := by
    intro y
    fin_cases y <;> rfl
  simp only [key]
  decide +kernel

end MPP.Solutions.Bsd438

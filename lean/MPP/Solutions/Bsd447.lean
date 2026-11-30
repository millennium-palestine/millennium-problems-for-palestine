import Mathlib

namespace MPP.Solutions.Bsd447

theorem main :
    letI : Fact (Nat.Prime 59) := ⟨by norm_num⟩
      ∀ a b : ZMod 59, (∑ x : ZMod 59, quadraticChar (ZMod 59) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (59 : ℤ) := by
  haveI hp : Fact (Nat.Prime 59) := ⟨by norm_num⟩
  have key : ∀ y : ZMod 59, quadraticChar (ZMod 59) y =
      ([0, 1, -1, 1, 1, 1, -1, 1, -1, 1, -1, -1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1, 1, -1, -1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, 1, 1, -1, -1, -1, -1, 1, -1, -1, -1, 1, 1, -1, 1, 1, -1, 1, -1, 1, -1, -1, -1, 1, -1] : List ℤ).getD y.val 0 := by
    intro y
    fin_cases y <;> rfl
  simp only [key]
  decide +kernel

end MPP.Solutions.Bsd447

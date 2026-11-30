import Mathlib

namespace MPP.Solutions.Bsd436

theorem main :
    letI : Fact (Nat.Prime 37) := ⟨by norm_num⟩
      ∀ a b : ZMod 37, (∑ x : ZMod 37, quadraticChar (ZMod 37) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (37 : ℤ) := by
  haveI hp : Fact (Nat.Prime 37) := ⟨by norm_num⟩
  have key : ∀ y : ZMod 37, quadraticChar (ZMod 37) y =
      ([0, 1, -1, 1, 1, -1, -1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, -1, -1, -1, -1, 1, -1, -1, -1, 1, 1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1] : List ℤ).getD y.val 0 := by
    intro y
    fin_cases y <;> rfl
  simp only [key]
  decide +kernel

end MPP.Solutions.Bsd436

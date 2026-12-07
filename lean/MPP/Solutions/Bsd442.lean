import Mathlib

namespace MPP.Solutions.Bsd442

theorem main :
    letI : Fact (Nat.Prime 53) := ⟨by norm_num⟩
      ∀ a b : ZMod 53, (∑ x : ZMod 53, quadraticChar (ZMod 53) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (53 : ℤ) := by
  haveI hp : Fact (Nat.Prime 53) := ⟨by norm_num⟩
  have key : ∀ y : ZMod 53, quadraticChar (ZMod 53) y =
      ([0, 1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, -1, 1, -1, 1, 1, 1, -1, -1, -1, -1, -1, -1, 1, 1, -1, -1, 1, 1, -1, -1, -1, -1, -1, -1, 1, 1, 1, -1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, -1, -1, 1] : List ℤ).getD y.val 0 := by
    intro y
    fin_cases y <;> rfl
  simp only [key]
  decide +kernel

end MPP.Solutions.Bsd442

import Mathlib

namespace MPP.Solutions.Bsd435

theorem main :
    letI : Fact (Nat.Prime 31) := ⟨by norm_num⟩
      ∀ a b : ZMod 31, (∑ x : ZMod 31, quadraticChar (ZMod 31) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (31 : ℤ) := by
  haveI hp : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  have key : ∀ y : ZMod 31, quadraticChar (ZMod 31) y =
      ([0, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, -1, 1, -1, 1, 1, 1, -1, -1, -1, -1, 1, -1, -1, 1, -1, -1] : List ℤ).getD y.val 0 := by
    intro y
    fin_cases y <;> rfl
  simp only [key]
  decide +kernel

end MPP.Solutions.Bsd435

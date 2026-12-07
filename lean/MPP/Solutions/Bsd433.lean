import Mathlib

namespace MPP.Solutions.Bsd433

theorem main :
    letI : Fact (Nat.Prime 23) := ⟨by norm_num⟩
      ∀ a b : ZMod 23, (∑ x : ZMod 23, quadraticChar (ZMod 23) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (23 : ℤ) := by
  haveI hp : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  have key : ∀ y : ZMod 23, quadraticChar (ZMod 23) y =
      ([0, 1, 1, 1, 1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, -1, 1, -1, -1, -1, -1] : List ℤ).getD y.val 0 := by
    intro y
    fin_cases y <;> rfl
  simp only [key]
  decide +kernel

end MPP.Solutions.Bsd433

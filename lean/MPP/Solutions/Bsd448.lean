import Mathlib

namespace MPP.Solutions.Bsd448

theorem main :
    letI : Fact (Nat.Prime 61) := ⟨by norm_num⟩
      ∀ a b : ZMod 61, (∑ x : ZMod 61, quadraticChar (ZMod 61) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (61 : ℤ) := by
  haveI hp : Fact (Nat.Prime 61) := ⟨by norm_num⟩
  have key : ∀ y : ZMod 61, quadraticChar (ZMod 61) y =
      ([0, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1, -1, 1, 1, 1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, -1, 1, -1, -1, -1, -1, -1, -1, 1, -1, 1, -1, -1, 1, -1, 1, 1, -1, -1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1] : List ℤ).getD y.val 0 := by
    intro y
    fin_cases y <;> rfl
  simp only [key]
  decide +kernel

end MPP.Solutions.Bsd448

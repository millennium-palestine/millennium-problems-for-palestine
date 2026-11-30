import Mathlib

namespace MPP.Solutions.Bsd434

theorem main :
    letI : Fact (Nat.Prime 29) := ⟨by norm_num⟩
      ∀ a b : ZMod 29, (∑ x : ZMod 29, quadraticChar (ZMod 29) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (29 : ℤ) := by
  haveI hp : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  have key : ∀ y : ZMod 29, quadraticChar (ZMod 29) y =
      ([0, 1, -1, -1, 1, 1, 1, 1, -1, 1, -1, -1, -1, 1, -1, -1, 1, -1, -1, -1, 1, -1, 1, 1, 1, 1, -1, -1, 1] : List ℤ).getD y.val 0 := by
    intro y
    fin_cases y <;> rfl
  simp only [key]
  decide +kernel

end MPP.Solutions.Bsd434

import Mathlib

namespace MPP.Solutions.Bsd451

theorem main :
    letI : Fact (Nat.Prime 73) := ⟨by norm_num⟩
      ∀ a b : ZMod 73, (∑ x : ZMod 73, quadraticChar (ZMod 73) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (73 : ℤ) := by
  haveI hp : Fact (Nat.Prime 73) := ⟨by norm_num⟩
  have key : ∀ y : ZMod 73, quadraticChar (ZMod 73) y =
      ([0, 1, 1, 1, 1, -1, 1, -1, 1, 1, -1, -1, 1, -1, -1, -1, 1, -1, 1, 1, -1, -1, -1, 1, 1, 1, -1, 1, -1, -1, -1, -1, 1, -1, -1, 1, 1, 1, 1, -1, -1, 1, -1, -1, -1, -1, 1, -1, 1, 1, 1, -1, -1, -1, 1, 1, -1, 1, -1, -1, -1, 1, -1, -1, 1, 1, -1, 1, -1, 1, 1, 1, 1] : List ℤ).getD y.val 0 := by
    intro y
    fin_cases y <;> rfl
  simp only [key]
  decide +kernel

end MPP.Solutions.Bsd451

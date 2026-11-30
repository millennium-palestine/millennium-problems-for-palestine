import Mathlib

namespace MPP.Solutions.Bsd439

theorem main :
    letI : Fact (Nat.Prime 47) := ⟨by norm_num⟩
      ∀ a b : ZMod 47, (∑ x : ZMod 47, quadraticChar (ZMod 47) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (47 : ℤ) := by
  haveI hp : Fact (Nat.Prime 47) := ⟨by norm_num⟩
  have key : ∀ y : ZMod 47, quadraticChar (ZMod 47) y =
      ([0, 1, 1, 1, 1, -1, 1, 1, 1, 1, -1, -1, 1, -1, 1, -1, 1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 1, 1, -1, -1, -1, 1, -1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, -1, -1, -1] : List ℤ).getD y.val 0 := by
    intro y
    fin_cases y <;> rfl
  simp only [key]
  decide +kernel

end MPP.Solutions.Bsd439

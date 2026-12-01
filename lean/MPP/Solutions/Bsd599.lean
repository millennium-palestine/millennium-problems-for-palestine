import Mathlib

namespace MPP.Solutions.Bsd599

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem main :
    letI : Fact (Nat.Prime 233) := ⟨by norm_num⟩
    ∀ a b : ZMod 233, 174 ≤ a.val → a.val < 203 → (∑ x : ZMod 233, quadraticChar (ZMod 233) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (233 : ℤ) := by
  haveI hp : Fact (Nat.Prime 233) := ⟨by norm_num⟩
  have key : ∀ y : ZMod 233, quadraticChar (ZMod 233) y =
      ((((11407298157331152343070632129032946256988158338589093115578919345316758 : ℕ) >>> y.val) % 2 : ℕ) : ℤ) - ((((2396194536249975231798879595521104647914059605751679994746129102281832 : ℕ) >>> y.val) % 2 : ℕ) : ℤ) := by
    intro y
    fin_cases y <;> rfl
  simp only [key]
  decide +kernel

end MPP.Solutions.Bsd599

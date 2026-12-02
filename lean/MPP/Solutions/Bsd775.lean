import Mathlib

namespace MPP.Solutions.Bsd775

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem main :
    letI : Fact (Nat.Prime 281) := ⟨by norm_num⟩
    ∀ a b : ZMod 281, 32 ≤ a.val → a.val < 40 → (∑ x : ZMod 281, quadraticChar (ZMod 281) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (281 : ℤ) := by
  haveI hp : Fact (Nat.Prime 281) := ⟨by norm_num⟩
  have key : ∀ y : ZMod 281, quadraticChar (ZMod 281) y =
      ((((3335512621666647477180763715801135334944612684158658211820507123833350750386829871030 : ℕ) >>> y.val) % 2 : ℕ) : ℤ) - ((((549825162784810664658160097845902478340200993945620830683117695644457820023587125320 : ℕ) >>> y.val) % 2 : ℕ) : ℤ) := by
    intro y
    fin_cases y <;> rfl
  simp only [key]
  decide +kernel

end MPP.Solutions.Bsd775

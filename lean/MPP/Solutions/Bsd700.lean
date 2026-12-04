import Mathlib

namespace MPP.Solutions.Bsd700

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem main :
    letI : Fact (Nat.Prime 271) := ⟨by norm_num⟩
    ∀ a b : ZMod 271, 128 ≤ a.val → a.val < 136 → (∑ x : ZMod 271, quadraticChar (ZMod 271) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (271 : ℤ) := by
  haveI hp : Fact (Nat.Prime 271) := ⟨by norm_num⟩
  have key : ∀ y : ZMod 271, quadraticChar (ZMod 271) y =
      ((((535085064958530634767033622085250785900246216994172156630855133189881184858361782 : ℕ) >>> y.val) % 2 : ℕ) : ℤ) - ((((3259190115169846456872540414679434578635704640529537845814090979581416247183061064 : ℕ) >>> y.val) % 2 : ℕ) : ℤ) := by
    intro y
    fin_cases y <;> rfl
  simp only [key]
  decide +kernel

end MPP.Solutions.Bsd700

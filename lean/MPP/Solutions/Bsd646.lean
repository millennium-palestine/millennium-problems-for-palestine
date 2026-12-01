import Mathlib

namespace MPP.Solutions.Bsd646

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem main :
    letI : Fact (Nat.Prime 263) := ⟨by norm_num⟩
    ∀ a b : ZMod 263, 132 ≤ a.val → a.val < 165 → (∑ x : ZMod 263, quadraticChar (ZMod 263) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (263 : ℤ) := by
  haveI hp : Fact (Nat.Prime 263) := ⟨by norm_num⟩
  have key : ∀ y : ZMod 263, quadraticChar (ZMod 263) y =
      ((((594840964307296816185063038393585183677063853173192926460230716038812197665630 : ℕ) >>> y.val) % 2 : ℕ) : ℤ) - ((((14226546458069176198032023042718467021541494184028799270590340036974068396246176 : ℕ) >>> y.val) % 2 : ℕ) : ℤ) := by
    intro y
    fin_cases y <;> rfl
  simp only [key]
  decide +kernel

end MPP.Solutions.Bsd646

import Mathlib

namespace MPP.Solutions.Bsd727b

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem main :
    letI : Fact (Nat.Prime 383) := ⟨by norm_num⟩
    ∀ a b : ZMod 383, 16 ≤ a.val → a.val < 32 → (∑ x : ZMod 383, quadraticChar (ZMod 383) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (383 : ℤ) := by
  haveI hp : Fact (Nat.Prime 383) := ⟨by norm_num⟩
  have key : ∀ y : ZMod 383, quadraticChar (ZMod 383) y =
      (((((647545172998134820625627072125767679815668818374617299498485208808346235928621867364602446548445019865435568296926) : ℕ) >>> y.val) % 2 : ℕ) : ℤ) - (((((19053457925199104785513892977946039222724200816858106034475661493314514649819983438342530680894012800537878426856480) : ℕ) >>> y.val) % 2 : ℕ) : ℤ) := by
    intro y
    fin_cases y <;> rfl
  simp only [key]
  decide +kernel

end MPP.Solutions.Bsd727b

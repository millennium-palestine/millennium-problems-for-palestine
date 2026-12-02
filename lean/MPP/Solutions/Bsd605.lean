import Mathlib

namespace MPP.Solutions.Bsd605

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem main :
    letI : Fact (Nat.Prime 239) := ⟨by norm_num⟩
    ∀ a b : ZMod 239, 116 ≤ a.val → a.val < 145 → (∑ x : ZMod 239, quadraticChar (ZMod 239) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (239 : ℤ) := by
  haveI hp : Fact (Nat.Prime 239) := ⟨by norm_num⟩
  have key : ∀ y : ZMod 239, quadraticChar (ZMod 239) y =
      (((((7065734077645836540429506696338911894775431419613439055992324412120958) : ℕ) >>> y.val) % 2 : ℕ) : ℤ) - (((((876357798311546328251219243675120346018966517018196040004810776234188928) : ℕ) >>> y.val) % 2 : ℕ) : ℤ) := by
    intro y
    fin_cases y <;> rfl
  simp only [key]
  decide +kernel

end MPP.Solutions.Bsd605

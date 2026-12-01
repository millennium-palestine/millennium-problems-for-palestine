import Mathlib

namespace MPP.Solutions.Bsd585

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem main :
    letI : Fact (Nat.Prime 229) := ⟨by norm_num⟩
    ∀ a b : ZMod 229, 174 ≤ a.val → a.val < 203 → (∑ x : ZMod 229, quadraticChar (ZMod 229) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (229 : ℤ) := by
  haveI hp : Fact (Nat.Prime 229) := ⟨by norm_num⟩
  have key : ∀ y : ZMod 229, quadraticChar (ZMod 229) y =
      ((((622496887405363581323637999554697472253602734436003095745513373030970 : ℕ) >>> y.val) % 2 : ℕ) : ℤ) - ((((240221405943456892105706483229930709302785887085295223649802154943940 : ℕ) >>> y.val) % 2 : ℕ) : ℤ) := by
    intro y
    fin_cases y <;> rfl
  simp only [key]
  decide +kernel

end MPP.Solutions.Bsd585

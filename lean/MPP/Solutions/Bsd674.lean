import Mathlib

namespace MPP.Solutions.Bsd674

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem main :
    letI : Fact (Nat.Prime 269) := ⟨by norm_num⟩
    ∀ a b : ZMod 269, 192 ≤ a.val → a.val < 200 → (∑ x : ZMod 269, quadraticChar (ZMod 269) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (269 : ℤ) := by
  haveI hp : Fact (Nat.Prime 269) := ⟨by norm_num⟩
  have key : ∀ y : ZMod 269, quadraticChar (ZMod 269) y =
      (((((580539669191279374314387280562189650426427849693336474503682780225423163520019058 : ℕ)) >>> y.val) % 2 : ℕ) : ℤ) - (((((368029125840814898595506228628981690707559864687591026107553747967401194490336652 : ℕ)) >>> y.val) % 2 : ℕ) : ℤ) := by
    intro y
    fin_cases y <;> rfl
  simp only [key]
  decide +kernel

end MPP.Solutions.Bsd674

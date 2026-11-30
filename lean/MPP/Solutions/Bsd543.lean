import Mathlib

namespace MPP.Solutions.Bsd543

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem main :
    letI : Fact (Nat.Prime 197) := ⟨by norm_num⟩
      ∀ a b : ZMod 197, 175 ≤ a.val → a.val < 200 → (∑ x : ZMod 197, quadraticChar (ZMod 197) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (197 : ℤ) := by
  haveI hp : Fact (Nat.Prime 197) := ⟨by norm_num⟩
  have key : ∀ y : ZMod 197, quadraticChar (ZMod 197) y = (((((118293807873742757827437296739134280345237452048103702628050 : ℕ) >>> y.val) % 2 : ℕ) : ℤ) - ((((82573447658631026615307964803511044970037922174745401784620 : ℕ) >>> y.val) % 2 : ℕ) : ℤ)) := by
    intro y
    fin_cases y <;> rfl
  simp only [key]
  decide +kernel

end MPP.Solutions.Bsd543


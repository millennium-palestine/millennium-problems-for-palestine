import Mathlib

namespace MPP.Solutions.Bsd999d

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem main :
    letI : Fact (Nat.Prime 317) := ⟨by norm_num⟩
    ∀ a b : ZMod 317, 42 ≤ a.val → a.val < 56 → (∑ x : ZMod 317, quadraticChar (ZMod 317) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (317 : ℤ) := by
  haveI hp : Fact (Nat.Prime 317) := ⟨by norm_num⟩
  have key : ∀ y : ZMod 317, quadraticChar (ZMod 317) y =
      (((((157369238136686112970781192890630969999092085396861042834556831330300265560874800463414770634450) : ℕ) >>> y.val) % 2 : ℕ) : ℤ) - (((((109629141353427647328596520380563044326245979897720553408823369647477200161705268289455490232620) : ℕ) >>> y.val) % 2 : ℕ) : ℤ) := by
    intro y
    fin_cases y <;> rfl
  simp only [key]
  decide +kernel

end MPP.Solutions.Bsd999d

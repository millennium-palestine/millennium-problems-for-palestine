import Mathlib

namespace MPP.Solutions.Bsd386d

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem main :
    letI : Fact (Nat.Prime 379) := ⟨by norm_num⟩
    ∀ a b : ZMod 379, 232 ≤ a.val → a.val < 240 → (∑ x : ZMod 379, quadraticChar (ZMod 379) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (379 : ℤ) := by
  haveI hp : Fact (Nat.Prime 379) := ⟨by norm_num⟩
  have key : ∀ y : ZMod 379, quadraticChar (ZMod 379) y =
      ((((478477991515353825029829027172829308466987114995193957118333899100165792846537359700782647040452668930626625815154 : ℕ) >>> y.val) % 2 : ℕ) : ℤ) - ((((752834702121973650353890975956658622941754737206851251255050269782513012512750471905913173424700944844580498881932 : ℕ) >>> y.val) % 2 : ℕ) : ℤ) := by
    intro y
    fin_cases y <;> rfl
  simp only [key]
  decide +kernel

end MPP.Solutions.Bsd386d

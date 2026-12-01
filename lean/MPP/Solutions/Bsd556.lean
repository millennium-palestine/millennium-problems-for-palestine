import Mathlib

namespace MPP.Solutions.Bsd556

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem main :
    letI : Fact (Nat.Prime 211) := ⟨by norm_num⟩
      ∀ a b : ZMod 211, 108 ≤ a.val → a.val < 135 → (∑ x : ZMod 211, quadraticChar (ZMod 211) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (211 : ℤ) := by
  haveI hp : Fact (Nat.Prime 211) := ⟨by norm_num⟩
  have key : ∀ y : ZMod 211, quadraticChar (ZMod 211) y =
      ((((1276851644109113882183330310376468972669945505335701621656087154 : ℕ) >>> y.val) % 2 : ℕ) : ℤ) - ((((2014157470533298202126608054738232037295526225931458105041130892 : ℕ) >>> y.val) % 2 : ℕ) : ℤ) := by
    intro y
    fin_cases y <;> rfl
  simp only [key]
  decide +kernel

end MPP.Solutions.Bsd556

import Mathlib

namespace MPP.Solutions.Bsd984

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem main :
    letI : Fact (Nat.Prime 313) := ⟨by norm_num⟩
    ∀ a b : ZMod 313, 112 ≤ a.val → a.val < 126 → (∑ x : ZMod 313, quadraticChar (ZMod 313) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (313 : ℤ) := by
  haveI hp : Fact (Nat.Prime 313) := ⟨by norm_num⟩
  have key : ∀ y : ZMod 313, quadraticChar (ZMod 313) y =
      (((((16017569878755853917349457629960494352338426658084572966766104817661640601391076862541857373022) : ℕ) >>> y.val) % 2 : ℕ) : ℤ) - (((((669828839376256101361649449489131542995202422826776798445157743449451006270177434512533931168) : ℕ) >>> y.val) % 2 : ℕ) : ℤ) := by
    intro y
    fin_cases y <;> rfl
  simp only [key]
  decide +kernel

end MPP.Solutions.Bsd984

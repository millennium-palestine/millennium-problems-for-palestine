import Mathlib

namespace MPP.Solutions.Bsd574

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem main :
    letI : Fact (Nat.Prime 227) := ⟨by norm_num⟩
    ∀ a b : ZMod 227, 174 ≤ a.val → a.val < 203 → (∑ x : ZMod 227, quadraticChar (ZMod 227) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (227 : ℤ) := by
  haveI hp : Fact (Nat.Prime 227) := ⟨by norm_num⟩
  have key : ∀ y : ZMod 227, quadraticChar (ZMod 227) y =
      ((((64921184177694085253139702133910157218476815637784532535037175340698 : ℕ) >>> y.val) % 2 : ℕ) : ℤ) - ((((150758389159511033104196418562246888170620339742540047313791706653028 : ℕ) >>> y.val) % 2 : ℕ) : ℤ) := by
    intro y
    fin_cases y <;> rfl
  simp only [key]
  decide +kernel

end MPP.Solutions.Bsd574

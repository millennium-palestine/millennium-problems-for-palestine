import Mathlib

namespace MPP.Solutions.Bsd438

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem main : letI : Fact (Nat.Prime 43) := ⟨by norm_num⟩
    ∀ a b : ZMod 43, (∑ x : ZMod 43, quadraticChar (ZMod 43) (x ^ 3 + a * x + b)) ^ 2 ≤ 4 * (43 : ℤ) := by
  decide +kernel

end MPP.Solutions.Bsd438

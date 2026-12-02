import Mathlib
import MPP.Solutions.Bsd234
import MPP.Solutions.Bsd238
import MPP.Solutions.Bsd588

namespace MPP.Solutions.Bsd589

theorem main : ∀ (K : Type) [Field K] [DecidableEq K] [IsAlgClosed K] (W : WeierstrassCurve K) [W.IsElliptic],
    (2 : K) ≠ 0 → ∀ e : ℕ, (2 ^ e) ^ 2 ≤ Nat.card {P : W.toAffine.Point // (2 ^ e : ℕ) • P = 0} := by
  intro K _ _ _ W _ h2 e
  have hsurj : ∀ x : W.toAffine.Point, ∃ y : W.toAffine.Point, (2 : ℕ) • y = x :=
    fun x => MPP.Solutions.Bsd588.main K W x
  have h2sq : 2 ^ 2 ≤ Nat.card {x : W.toAffine.Point // (2 : ℕ) • x = 0} := by
    have h4 := MPP.Solutions.Bsd234.main K W h2
    norm_num
    exact h4
  exact MPP.Solutions.Bsd238.main W.toAffine.Point 2 hsurj h2sq e

end MPP.Solutions.Bsd589

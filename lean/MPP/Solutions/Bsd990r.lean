import Mathlib

namespace MPP.Solutions.Bsd990r

theorem main : ∀ (b : ZMod 41) (n : ℕ),
    ((Polynomial.X ^ 3 + Polynomial.C b : Polynomial (ZMod 41)) ^ 20).coeff n =
      if 3 ∣ n then ((Nat.choose 20 (n / 3) : ℕ) : ZMod 41) * b ^ (20 - n / 3) else 0 := by
  intro b n
  have h : (Polynomial.X ^ 3 + Polynomial.C b : Polynomial (ZMod 41)) ^ 20 =
      Polynomial.expand (ZMod 41) 3 ((Polynomial.X + Polynomial.C b) ^ 20) := by
    simp [map_pow]
  rw [h, Polynomial.coeff_expand (by norm_num)]
  split_ifs with hd
  · rw [Polynomial.coeff_X_add_C_pow]
    exact mul_comm _ _
  · rfl

end MPP.Solutions.Bsd990r

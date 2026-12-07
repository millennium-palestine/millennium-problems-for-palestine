import Mathlib

namespace MPP.Solutions.Bsd990t

theorem main : ∀ (b : ZMod 43) (n : ℕ),
    ((Polynomial.X ^ 3 + Polynomial.C b : Polynomial (ZMod 43)) ^ 21).coeff n =
      if 3 ∣ n then ((Nat.choose 21 (n / 3) : ℕ) : ZMod 43) * b ^ (21 - n / 3) else 0 := by
  intro b n
  have h : (Polynomial.X ^ 3 + Polynomial.C b : Polynomial (ZMod 43)) ^ 21 =
      Polynomial.expand (ZMod 43) 3 ((Polynomial.X + Polynomial.C b) ^ 21) := by
    simp [map_pow]
  rw [h, Polynomial.coeff_expand (by norm_num)]
  split_ifs with hd
  · rw [Polynomial.coeff_X_add_C_pow]
    exact mul_comm _ _
  · rfl

end MPP.Solutions.Bsd990t

import Mathlib

namespace MPP.Solutions.Bsd990v

theorem main : ∀ (b : ZMod 47) (n : ℕ),
    ((Polynomial.X ^ 3 + Polynomial.C b : Polynomial (ZMod 47)) ^ 23).coeff n =
      if 3 ∣ n then ((Nat.choose 23 (n / 3) : ℕ) : ZMod 47) * b ^ (23 - n / 3) else 0 := by
  intro b n
  have h : (Polynomial.X ^ 3 + Polynomial.C b : Polynomial (ZMod 47)) ^ 23 =
      Polynomial.expand (ZMod 47) 3 ((Polynomial.X + Polynomial.C b) ^ 23) := by
    simp [map_pow]
  rw [h, Polynomial.coeff_expand (by norm_num)]
  split_ifs with hd
  · rw [Polynomial.coeff_X_add_C_pow]
    exact mul_comm _ _
  · rfl

end MPP.Solutions.Bsd990v

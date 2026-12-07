import Mathlib

namespace MPP.Solutions.Bsd183a

theorem main : ∀ (p : ℕ) [Fact p.Prime] (a b : ZMod p), 2 < p →
    ((Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b) ^ ((p - 1) / 2)) ^ 2 *
      (Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b) =
    Polynomial.X ^ (3 * p) + Polynomial.C a * Polynomial.X ^ p + Polynomial.C b := by
  intro p _ a b hp
  have hodd : p % 2 = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with h | h <;> omega
  set f : Polynomial (ZMod p) := Polynomial.X ^ 3 + Polynomial.C a * Polynomial.X + Polynomial.C b with hf
  have hfp : f ^ p = Polynomial.X ^ (3 * p) + Polynomial.C a * Polynomial.X ^ p + Polynomial.C b := by
    rw [hf, add_pow_char, add_pow_char, mul_pow, ← pow_mul, ← Polynomial.C_pow, ← Polynomial.C_pow,
      ZMod.pow_card, ZMod.pow_card]
  rw [← pow_mul, ← pow_succ, show (p - 1) / 2 * 2 + 1 = p by omega, hfp]

end MPP.Solutions.Bsd183a

import Mathlib

namespace MPP.Solutions.Bsd765

theorem main : ∀ (g : ℕ → ℤ), g 1 = 1 → (∀ m n : ℕ, Nat.Coprime m n → g (m * n) = g m * g n) →
    (∀ p k : ℕ, p.Prime → |(g (p ^ k) : ℝ)| ≤ ((k : ℝ) + 1) * Real.sqrt (p : ℝ) ^ k) →
    ∀ n : ℕ, 0 < n → |(g n : ℝ)| ≤ (n.divisors.card : ℝ) * Real.sqrt (n : ℝ) := by
  intro g h1 hmul hpp n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp _ =>
    intro _
    have hs : Real.sqrt ((p : ℝ) ^ k) = Real.sqrt (p : ℝ) ^ k := by
      have h2 : (p : ℝ) ^ k = (Real.sqrt (p : ℝ) ^ k) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg p)]
      rw [h2, Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) k)]
    have hd : (p ^ k).divisors.card = k + 1 := by
      rw [Nat.divisors_prime_pow hp k, Finset.card_map, Finset.card_range]
    rw [hd, Nat.cast_pow, hs]
    push_cast
    exact hpp p k hp
  | zero => intro h; omega
  | one => intro _; simp [h1]
  | coprime a b ha hb hab iha ihb =>
    intro _
    have ha0 : 0 < a := by omega
    have hb0 : 0 < b := by omega
    rw [hmul a b hab, Int.cast_mul, abs_mul, Nat.Coprime.card_divisors_mul hab]
    push_cast
    rw [Real.sqrt_mul (Nat.cast_nonneg a)]
    calc |(g a : ℝ)| * |(g b : ℝ)|
        ≤ ((a.divisors.card : ℝ) * Real.sqrt (a : ℝ)) * ((b.divisors.card : ℝ) * Real.sqrt (b : ℝ)) :=
          mul_le_mul (iha ha0) (ihb hb0) (abs_nonneg _) (by positivity)
      _ = _ := by ring

end MPP.Solutions.Bsd765

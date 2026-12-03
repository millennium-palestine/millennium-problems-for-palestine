import Mathlib

namespace MPP.Solutions.Bsd193b

theorem main : ∀ (c : ℕ → ℕ) (q : ℕ), c 1 = 1 →
    (∀ m n : ℕ, Nat.Coprime m n → c (m * n) = c m * c n) →
    (∀ p k : ℕ, p.Prime → p ≠ q → 0 < k → c (p ^ k) = (p ^ k) ^ 2) →
    ∀ m : ℕ, 0 < m → ¬ q ∣ m → c m = m ^ 2 := by
  intro c q hc1 hmul hpp m
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    intro _ hnd
    exact hpp p n hp (fun h => hnd (by rw [← h]; exact dvd_pow_self p (by omega))) hn
  | zero =>
    intro h
    exact absurd h (lt_irrefl 0)
  | one =>
    intro _ _
    simp [hc1]
  | coprime a b ha hb hab iha ihb =>
    intro _ hnd
    have ha0 : 0 < a := by omega
    have hb0 : 0 < b := by omega
    have hqa : ¬ q ∣ a := fun h => hnd (dvd_mul_of_dvd_left h b)
    have hqb : ¬ q ∣ b := fun h => hnd (dvd_mul_of_dvd_right h a)
    rw [hmul a b hab, iha ha0 hqa, ihb hb0 hqb, mul_pow]

end MPP.Solutions.Bsd193b

import Mathlib

namespace MPP.Solutions.Bsd923

open PowerSeries

theorem main : ∀ (p : ℕ), p.Prime → ∀ (ε : ℤ) (c : ℕ → ℤ),
    (ε = 1 ∨ ε = -1 ∨ ε = 0) →
    PowerSeries.mk c * (1 - PowerSeries.C ε * PowerSeries.X) = 1 →
    ∀ k : ℕ, |(c k : ℝ)| ≤ ((k : ℝ) + 1) * Real.sqrt (p : ℝ) ^ k := by
  intro p hp ε c hε h k
  have h' : PowerSeries.mk c - PowerSeries.C ε * (PowerSeries.X * PowerSeries.mk c) = 1 := by
    rw [← h]; ring
  have hrec : ∀ n : ℕ, c (n + 1) = ε * c n := by
    intro n
    have := congrArg (PowerSeries.coeff (n + 1)) h'
    have hne : n + 1 ≠ 0 := Nat.succ_ne_zero n
    rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, PowerSeries.coeff_one, if_neg hne] at this
    linarith
  have h0 : c 0 = 1 := by
    have := congrArg (PowerSeries.coeff 0) h'
    simpa using this
  have hpow : ∀ n : ℕ, c n = ε ^ n := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ m ih => rw [hrec m, ih]; ring
  have hε1 : |(ε : ℝ)| ≤ 1 := by
    rcases hε with rfl | rfl | rfl <;> norm_num
  have h1 : |(c k : ℝ)| ≤ 1 := by
    rw [hpow k]
    push_cast
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hε1
  have hp1 : (1 : ℝ) ≤ Real.sqrt (p : ℝ) := by
    have hp2 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hp2
  have hpk : (1 : ℝ) ≤ Real.sqrt (p : ℝ) ^ k := one_le_pow₀ hp1
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have hm := mul_le_mul hk1 hpk zero_le_one (by linarith)
  linarith

end MPP.Solutions.Bsd923

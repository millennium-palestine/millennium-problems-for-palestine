import Mathlib

namespace MPP.Solutions.Bsd767

theorem main : ∀ (a p : ℤ) (c : ℕ → ℤ),
    PowerSeries.mk c * (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C p * PowerSeries.X ^ 2) = 1 →
    c 0 = 1 ∧ c 1 = a ∧ ∀ k : ℕ, c (k + 2) = a * c (k + 1) - p * c k := by
  intro a p c h
  have hexp : PowerSeries.mk c * (1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C p * PowerSeries.X ^ 2)
      = PowerSeries.mk c - PowerSeries.C a * (PowerSeries.X * PowerSeries.mk c)
        + PowerSeries.C p * (PowerSeries.X ^ 2 * PowerSeries.mk c) := by ring
  have hco : ∀ n : ℕ, PowerSeries.coeff n (PowerSeries.mk c - PowerSeries.C a * (PowerSeries.X * PowerSeries.mk c)
      + PowerSeries.C p * (PowerSeries.X ^ 2 * PowerSeries.mk c)) = PowerSeries.coeff n (1 : PowerSeries ℤ) :=
    fun n => by rw [← hexp, h]
  have h0 := hco 0
  have h1 := hco 1
  simp only [map_add, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one] at h0
  simp only [map_add, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one] at h1
  refine ⟨?_, ?_, fun k => ?_⟩
  · simpa using h0
  · have hc0 : c 0 = 1 := by simpa using h0
    norm_num [hc0] at h1
    linarith
  · have hk := hco (k + 2)
    simp only [map_add, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one] at hk
    simp at hk
    linarith

end MPP.Solutions.Bsd767

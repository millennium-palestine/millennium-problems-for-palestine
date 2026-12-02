import Mathlib

namespace MPP.Solutions.Bsd768

open LSeries

theorem main : ∀ s : ℂ, 3 / 2 < s.re →
    LSeriesSummable (fun n : ℕ => (((n.divisors.card : ℝ) * Real.sqrt (n : ℝ) : ℝ) : ℂ)) s := by
  intro s hs
  set t : ℂ := s - ((1 / 2 : ℝ) : ℂ) with ht_def
  have ht : 1 < t.re := by
    rw [ht_def, Complex.sub_re, Complex.ofReal_re]
    linarith
  have hone : LSeriesSummable (fun _ : ℕ => (1 : ℂ)) t := LSeriesSummable_one_iff.mpr ht
  have hconv := hone.convolution hone
  have hC : ∀ n : ℕ, LSeries.convolution (fun _ : ℕ => (1 : ℂ)) (fun _ => 1) n =
      ((n.divisors.card : ℕ) : ℂ) := by
    intro n
    rw [LSeries.convolution_def]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [← Nat.map_div_right_divisors, Finset.card_map]
  unfold LSeriesSummable at hconv ⊢
  refine Summable.of_norm_bounded
    (g := fun n => ‖term (LSeries.convolution (fun _ : ℕ => (1 : ℂ)) (fun _ => 1)) t n‖)
    (summable_norm_iff.mpr hconv) ?_
  intro n
  apply le_of_eq
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [term_of_ne_zero hn, term_of_ne_zero hn, hC n, norm_div, norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.norm_real,
      Complex.norm_natCast, ht_def, Complex.sub_re, Complex.ofReal_re,
      Real.norm_of_nonneg (by positivity), Real.sqrt_eq_rpow, Real.rpow_sub hn']
    have h1 : (0 : ℝ) < (n : ℝ) ^ s.re := Real.rpow_pos_of_pos hn' _
    have h2 : (0 : ℝ) < (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hn' _
    field_simp

end MPP.Solutions.Bsd768

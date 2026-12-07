import Mathlib

namespace MPP.Solutions.Bsd769

open LSeries

theorem main : ∀ (f : ℕ → ℂ) (g : ℕ → ℝ) (s : ℂ), (∀ n : ℕ, ‖f n‖ ≤ g n) →
    LSeriesSummable (fun n : ℕ => ((g n : ℝ) : ℂ)) s → LSeriesSummable f s := by
  intro f g s hfg hg
  unfold LSeriesSummable at hg ⊢
  refine Summable.of_norm_bounded (g := fun n => ‖term (fun n : ℕ => ((g n : ℝ) : ℂ)) s n‖)
    (summable_norm_iff.mpr hg) ?_
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [term_of_ne_zero hn, term_of_ne_zero hn, norm_div, norm_div]
    gcongr
    rw [Complex.norm_real, Real.norm_of_nonneg ((norm_nonneg _).trans (hfg n))]
    exact hfg n

end MPP.Solutions.Bsd769

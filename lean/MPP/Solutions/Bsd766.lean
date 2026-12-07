import Mathlib

namespace MPP.Solutions.Bsd766

theorem main : ∀ (p a : ℝ) (c : ℕ → ℝ), 0 ≤ p → a ^ 2 ≤ 4 * p → c 0 = 1 → c 1 = a →
    (∀ k : ℕ, c (k + 2) = a * c (k + 1) - p * c k) →
    ∀ k : ℕ, |c k| ≤ ((k : ℝ) + 1) * Real.sqrt p ^ k := by
  intro p a c hp ha hc0 hc1 hrec
  rcases eq_or_lt_of_le ha with heq | hlt
  · -- degenerate case a ^ 2 = 4 p: the sequence is explicit
    have hp' : p = a ^ 2 / 4 := by linarith
    have hform : ∀ k : ℕ, c k = ((k : ℝ) + 1) * (a / 2) ^ k ∧
        c (k + 1) = ((k : ℝ) + 2) * (a / 2) ^ (k + 1) := by
      intro k
      induction k with
      | zero =>
        refine ⟨?_, ?_⟩
        · rw [hc0]; norm_num
        · rw [hc1]; ring
      | succ k ih =>
        obtain ⟨h1, h2⟩ := ih
        refine ⟨?_, ?_⟩
        · rw [h2]; push_cast; ring
        · show c (k + 2) = _
          rw [hrec k, h1, h2, hp']
          push_cast
          ring
    have hab : |a / 2| = Real.sqrt p := by
      rw [show p = (a / 2) ^ 2 by rw [hp']; ring, Real.sqrt_sq_eq_abs]
    intro k
    rw [(hform k).1, abs_mul, abs_pow, hab, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
  · -- strict case a ^ 2 < 4 p: Chebyshev form with θ = arccos (a / (2 √p))
    have hp0 : 0 < p := by nlinarith [sq_nonneg a]
    have hr0 : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = a / (2 * Real.sqrt p) := ⟨_, rfl⟩
    have hx2 : x ^ 2 < 1 := by
      rw [hx, div_pow, mul_pow, Real.sq_sqrt hp0.le, div_lt_one (by positivity)]
      nlinarith
    have hx1 : -1 < x := by nlinarith
    have hx2' : x < 1 := by nlinarith
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Real.arccos x := ⟨_, rfl⟩
    have hcos : Real.cos θ = x := by rw [hθ]; exact Real.cos_arccos hx1.le hx2'.le
    have hsin : Real.sin θ = Real.sqrt (1 - x ^ 2) := by rw [hθ]; exact Real.sin_arccos x
    have hs : 0 < Real.sin θ := by
      rw [hsin]; exact Real.sqrt_pos.mpr (by linarith)
    have hs0 : 0 ≤ Real.sin θ := hs.le
    have ha' : a = 2 * Real.sqrt p * Real.cos θ := by
      rw [hcos, hx]; field_simp
    have hp'' : p = Real.sqrt p ^ 2 := (Real.sq_sqrt hp0.le).symm
    -- |sin ((k + 1) θ)| ≤ (k + 1) sin θ
    have hL : ∀ n : ℕ, |Real.sin (((n : ℝ) + 1) * θ)| ≤ ((n : ℝ) + 1) * Real.sin θ := by
      intro n
      induction n with
      | zero => simp [abs_of_nonneg hs0]
      | succ n ih =>
        have e : (((n + 1 : ℕ) : ℝ) + 1) * θ = ((n : ℝ) + 1) * θ + θ := by push_cast; ring
        rw [e, Real.sin_add]
        have hc1 : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
        have hc2 : |Real.cos (((n : ℝ) + 1) * θ)| ≤ 1 := Real.abs_cos_le_one _
        have habs : |Real.sin θ| = Real.sin θ := abs_of_nonneg hs0
        calc |Real.sin (((n : ℝ) + 1) * θ) * Real.cos θ + Real.cos (((n : ℝ) + 1) * θ) * Real.sin θ|
            ≤ |Real.sin (((n : ℝ) + 1) * θ) * Real.cos θ|
              + |Real.cos (((n : ℝ) + 1) * θ) * Real.sin θ| := abs_add_le _ _
          _ = |Real.sin (((n : ℝ) + 1) * θ)| * |Real.cos θ|
              + |Real.cos (((n : ℝ) + 1) * θ)| * Real.sin θ := by rw [abs_mul, abs_mul, habs]
          _ ≤ |Real.sin (((n : ℝ) + 1) * θ)| * 1 + 1 * Real.sin θ :=
              add_le_add (mul_le_mul_of_nonneg_left hc1 (abs_nonneg _))
                (mul_le_mul_of_nonneg_right hc2 hs0)
          _ ≤ ((n : ℝ) + 1) * Real.sin θ + Real.sin θ := by linarith [ih]
          _ = (((n + 1 : ℕ) : ℝ) + 1) * Real.sin θ := by push_cast; ring
    -- the pair identity c k sin θ = √p^k sin ((k + 1) θ)
    have hpair : ∀ k : ℕ, c k * Real.sin θ = Real.sqrt p ^ k * Real.sin (((k : ℝ) + 1) * θ) ∧
        c (k + 1) * Real.sin θ = Real.sqrt p ^ (k + 1) * Real.sin (((k : ℝ) + 2) * θ) := by
      intro k
      induction k with
      | zero =>
        refine ⟨?_, ?_⟩
        · rw [hc0]; norm_num
        · rw [hc1, ha']
          have e : ((0 : ℕ) : ℝ) + 2 = 2 := by norm_num
          rw [e, Real.sin_two_mul]
          ring
      | succ k ih =>
        obtain ⟨h1, h2⟩ := ih
        refine ⟨?_, ?_⟩
        · have e1 : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
          rw [e1]
          exact h2
        · show c (k + 2) * Real.sin θ = _
          rw [hrec k]
          have hT : (((k + 1 : ℕ) : ℝ) + 2) * θ = ((k : ℝ) + 2) * θ + θ := by push_cast; ring
          have hB : ((k : ℝ) + 1) * θ = ((k : ℝ) + 2) * θ - θ := by ring
          rw [hB, Real.sin_sub] at h1
          rw [hT, Real.sin_add]
          have e : (a * c (k + 1) - p * c k) * Real.sin θ
              = a * (c (k + 1) * Real.sin θ) - p * (c k * Real.sin θ) := by ring
          rw [e, h2, h1, ha']
          linear_combination (-(Real.sqrt p ^ k) * (Real.sin (((k : ℝ) + 2) * θ) * Real.cos θ
            - Real.cos (((k : ℝ) + 2) * θ) * Real.sin θ)) * hp''
    intro k
    have h3 : |c k| * Real.sin θ ≤ ((k : ℝ) + 1) * Real.sqrt p ^ k * Real.sin θ := by
      calc |c k| * Real.sin θ = |c k * Real.sin θ| := by rw [abs_mul, abs_of_pos hs]
        _ = |Real.sqrt p ^ k * Real.sin (((k : ℝ) + 1) * θ)| := by rw [(hpair k).1]
        _ = Real.sqrt p ^ k * |Real.sin (((k : ℝ) + 1) * θ)| := by
            rw [abs_mul, abs_pow, abs_of_nonneg (Real.sqrt_nonneg p)]
        _ ≤ Real.sqrt p ^ k * (((k : ℝ) + 1) * Real.sin θ) :=
            mul_le_mul_of_nonneg_left (hL k) (pow_nonneg (Real.sqrt_nonneg p) k)
        _ = ((k : ℝ) + 1) * Real.sqrt p ^ k * Real.sin θ := by ring
    exact le_of_mul_le_mul_right h3 hs

end MPP.Solutions.Bsd766

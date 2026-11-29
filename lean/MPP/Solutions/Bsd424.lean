import Mathlib

namespace MPP.Solutions.Bsd424

theorem main : ∀ (p : ℕ) (a : ℤ) (c : ℕ → ℤ), c 0 = 1 → c 1 = a →
    (∀ k : ℕ, c (k + 2) = a * c (k + 1) - (p : ℤ) * c k) → a ^ 2 ≤ 4 * (p : ℤ) →
    ∀ k : ℕ, (c k) ^ 2 ≤ ((k : ℤ) + 1) ^ 2 * (p : ℤ) ^ k := by
  intro p a c h0 h1 hrec hdisc k
  have hnn : (0 : ℝ) ≤ (p : ℝ) - (a : ℝ) ^ 2 / 4 := by
    have : (a : ℝ) ^ 2 ≤ 4 * (p : ℝ) := by exact_mod_cast hdisc
    linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t ^ 2 = (p : ℝ) - (a : ℝ) ^ 2 / 4 :=
    ⟨Real.sqrt _, Real.sq_sqrt hnn⟩
  -- the two roots of X ^ 2 - a X + p, as complex numbers
  set α : ℂ := ⟨(a : ℝ) / 2, t⟩ with hα_def
  set β : ℂ := ⟨(a : ℝ) / 2, -t⟩ with hβ_def
  have hsum : α + β = (a : ℂ) := by
    apply Complex.ext <;> simp [α, β]
  have hprod : α * β = (p : ℂ) := by
    apply Complex.ext <;> simp [α, β] <;> nlinarith [ht]
  have hαn : ‖α‖ ^ 2 = (p : ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [α]
    nlinarith [ht]
  have hβn2 : ‖β‖ ^ 2 = (p : ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [β]
    nlinarith [ht]
  have hβn : ‖β‖ = ‖α‖ := by
    have h := norm_nonneg α
    have h' := norm_nonneg β
    nlinarith [hαn, hβn2]
  -- c_{n+1} = β c_n + α^{n+1}, cast to ℂ
  have hP : ∀ n : ℕ, ((c (n + 1) : ℤ) : ℂ) = β * ((c n : ℤ) : ℂ) + α ^ (n + 1) := by
    have hPP : ∀ n : ℕ, (((c (n + 1) : ℤ) : ℂ) = β * ((c n : ℤ) : ℂ) + α ^ (n + 1)) ∧
        (((c (n + 2) : ℤ) : ℂ) = β * ((c (n + 1) : ℤ) : ℂ) + α ^ (n + 2)) := by
      intro n
      induction n with
      | zero =>
        constructor
        · show ((c 1 : ℤ) : ℂ) = β * ((c 0 : ℤ) : ℂ) + α ^ 1
          rw [h1, h0, ← hsum]
          push_cast
          ring
        · show ((c 2 : ℤ) : ℂ) = β * ((c 1 : ℤ) : ℂ) + α ^ 2
          have e : c 2 = a * c 1 - (p : ℤ) * c 0 := hrec 0
          have e' : ((c 2 : ℤ) : ℂ) = (a : ℂ) * ((c 1 : ℤ) : ℂ) - (p : ℂ) * ((c 0 : ℤ) : ℂ) := by
            rw [e]
            push_cast
            ring
          rw [e', h1, h0, ← hsum, ← hprod]
          push_cast
          ring
      | succ m ih =>
        refine ⟨ih.2, ?_⟩
        have e : c (m + 1 + 1 + 1) = a * c (m + 1 + 1) - (p : ℤ) * c (m + 1) := hrec (m + 1)
        have e' : ((c (m + 1 + 1 + 1) : ℤ) : ℂ)
            = (a : ℂ) * ((c (m + 1 + 1) : ℤ) : ℂ) - (p : ℂ) * ((c (m + 1) : ℤ) : ℂ) := by
          rw [e]
          push_cast
          ring
        have ih2 := ih.2
        rw [e', ← hsum, ← hprod]
        linear_combination α * ih2
    exact fun n => (hPP n).1
  -- the norm bound ‖c_n‖ ≤ (n + 1) ‖α‖ ^ n
  have hbound : ∀ n : ℕ, ‖((c n : ℤ) : ℂ)‖ ≤ ((n : ℝ) + 1) * ‖α‖ ^ n := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ m ih =>
      rw [hP m]
      calc ‖β * ((c m : ℤ) : ℂ) + α ^ (m + 1)‖
          ≤ ‖β * ((c m : ℤ) : ℂ)‖ + ‖α ^ (m + 1)‖ := norm_add_le _ _
        _ = ‖α‖ * ‖((c m : ℤ) : ℂ)‖ + ‖α‖ ^ (m + 1) := by
          rw [norm_mul, norm_pow, hβn]
        _ ≤ ‖α‖ * (((m : ℝ) + 1) * ‖α‖ ^ m) + ‖α‖ ^ (m + 1) := by
          gcongr
        _ = (((m + 1 : ℕ) : ℝ) + 1) * ‖α‖ ^ (m + 1) := by
          push_cast
          ring
  have hk := hbound k
  have hsq : ((c k : ℤ) : ℝ) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 * (p : ℝ) ^ k := by
    have hnorm : ‖((c k : ℤ) : ℂ)‖ ^ 2 = ((c k : ℤ) : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    calc ((c k : ℤ) : ℝ) ^ 2 = ‖((c k : ℤ) : ℂ)‖ ^ 2 := hnorm.symm
      _ ≤ (((k : ℝ) + 1) * ‖α‖ ^ k) ^ 2 := by gcongr
      _ = ((k : ℝ) + 1) ^ 2 * (‖α‖ ^ 2) ^ k := by ring
      _ = ((k : ℝ) + 1) ^ 2 * (p : ℝ) ^ k := by rw [hαn]
  exact_mod_cast hsq

end MPP.Solutions.Bsd424

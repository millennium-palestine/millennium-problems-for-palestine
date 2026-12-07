import Mathlib

namespace MPP.Solutions.Pnp401

/-- Walk from level `c ≥ 0` with steps at least `-1`: the first passage to `-1`
splits the list. Induction on the list. -/
theorem decomp (H : Bool × Bool → ℤ) (hr : ∀ r, -1 ≤ H r) :
    ∀ (q : List (Bool × Bool)) (c : ℤ), 0 ≤ c →
      (∃ j, j ≤ q.length ∧ c + ((q.map H).take j).sum = -1) →
      ∃ p s : List (Bool × Bool), ∃ r : Bool × Bool, q = p ++ r :: s ∧ H r = -1 ∧
        c + (p.map H).sum = 0 ∧ ∀ j, j ≤ p.length → 0 ≤ c + ((p.map H).take j).sum
  | [], c, hc, ⟨j, hj, hs⟩ => by
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    simp at hs
    omega
  | r0 :: q', c, hc, ⟨j, hj, hs⟩ => by
    cases j with
    | zero =>
      simp at hs
      omega
    | succ j' =>
      simp only [List.length_cons] at hj
      simp only [List.map_cons, List.take_succ_cons, List.sum_cons] at hs
      have hr0 := hr r0
      by_cases hc1 : c + H r0 = -1
      · have hH0 : H r0 = -1 := by omega
        refine ⟨[], q', r0, rfl, hH0, by simp; omega, fun j hj => ?_⟩
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0
        simpa using hc
      · obtain ⟨p, s, r, hq, hr1, hsum, hpre⟩ :=
          decomp H hr q' (c + H r0) (by omega) ⟨j', by omega, by linarith⟩
        refine ⟨r0 :: p, s, r, by simp [hq], hr1, by simp [List.sum_cons] at hsum ⊢; linarith, ?_⟩
        intro j hj
        cases j with
        | zero => simpa using hc
        | succ j'' =>
          simp only [List.length_cons] at hj
          simp only [List.map_cons, List.take_succ_cons, List.sum_cons]
          have := hpre j'' (by omega)
          linarith

theorem main : ∀ (H : Bool × Bool → ℤ), (∀ r : Bool × Bool, H r = if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1) →
    ∀ q : List (Bool × Bool), (∃ j, j ≤ q.length ∧ ((q.map H).take j).sum = -1) →
    ∃ p s : List (Bool × Bool), ∃ r : Bool × Bool, q = p ++ r :: s ∧ H r = -1 ∧ (p.map H).sum = 0 ∧
      (∀ j, j ≤ p.length → 0 ≤ ((p.map H).take j).sum) := by
  intro H hH q hq
  have hr : ∀ r, -1 ≤ H r := fun r => by
    rw [hH r]
    split_ifs <;> norm_num
  have := decomp H hr q 0 le_rfl (by simpa using hq)
  simpa using this

end MPP.Solutions.Pnp401

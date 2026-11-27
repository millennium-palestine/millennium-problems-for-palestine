import Mathlib
import MPP.Solutions.Pnp303

namespace MPP.Solutions.Pnp311

theorem main : ∀ (n t m : ℕ) (g : (Fin 3 → Bool) → Bool) (x : List Bool), m ≤ n →
    ∃ D : List (List (ℕ × Bool)),
    (∀ a : ℕ → Bool, ((∀ i : Fin m, a i.val = x.getD i.val false) ∧
      ∀ s : Fin t, ∀ i : Fin n,
        a (n * (s.val + 1) + i.val) = g (fun j => a (n * s.val + (i.val + j.val) % n))) ↔
      ∀ d ∈ D, ∃ l ∈ d, a l.1 = l.2) ∧
    D.length ≤ 16 * n * t + m ∧ ∀ d ∈ D, ∀ l ∈ d, l.1 < n * (t + 1) := by
  intro n t m g x hm
  obtain ⟨D, hD, hlen, hvar⟩ := MPP.Solutions.Pnp303.main n t g
  refine ⟨D ++ (List.finRange m).map (fun i => [(i.val, x.getD i.val false)]), ?_, ?_, ?_⟩
  · intro a
    have hU : ∀ i : Fin m, (∃ l ∈ [(i.val, x.getD i.val false)], a l.1 = l.2) ↔
        a i.val = x.getD i.val false := by
      intro i
      simp
    constructor
    · rintro ⟨hx, hloc⟩ d hd
      rcases List.mem_append.mp hd with hd | hd
      · exact (hD a).mp hloc d hd
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd
        exact (hU i).mpr (hx i)
    · intro h
      refine ⟨fun i => (hU i).mp (h _ (List.mem_append.mpr (Or.inr
        (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)))), (hD a).mpr fun d hd =>
        h d (List.mem_append.mpr (Or.inl hd))⟩
  · rw [List.length_append, List.length_map, List.length_finRange]
    exact Nat.add_le_add_right hlen m
  · intro d hd l hl
    rcases List.mem_append.mp hd with hd | hd
    · exact hvar d hd l hl
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd
      rw [List.mem_singleton.mp hl]
      have hle : m ≤ n * (t + 1) := by nlinarith
      exact lt_of_lt_of_le i.isLt hle

end MPP.Solutions.Pnp311

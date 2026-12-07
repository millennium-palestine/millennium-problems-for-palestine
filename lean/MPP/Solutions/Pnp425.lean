import Mathlib

namespace MPP.Solutions.Pnp425

theorem main : ∀ (b : ℕ) (u v : List Bool), u.length ≤ b → v.length ≤ b →
    u ++ true :: List.replicate (b - u.length) false = v ++ true :: List.replicate (b - v.length) false → u = v := by
  intro b u
  induction u generalizing b with
  | nil =>
    intro v _ hv h
    cases v with
    | nil => rfl
    | cons y v' =>
      simp only [List.nil_append, List.length_nil, Nat.sub_zero, List.cons_append, List.cons.injEq] at h
      obtain ⟨-, ht⟩ := h
      have hmem : true ∈ List.replicate b false := by
        rw [ht]
        simp
      simp [List.mem_replicate] at hmem
  | cons x u' ih =>
    intro v hu hv h
    cases v with
    | nil =>
      simp only [List.nil_append, List.length_nil, Nat.sub_zero, List.cons_append, List.cons.injEq] at h
      obtain ⟨-, ht⟩ := h
      have hmem : true ∈ List.replicate b false := by
        rw [← ht]
        simp
      simp [List.mem_replicate] at hmem
    | cons y v' =>
      simp only [List.cons_append, List.length_cons, List.cons.injEq] at h hu hv
      obtain ⟨hxy, ht⟩ := h
      have e1 : b - 1 - u'.length = b - (u'.length + 1) := by omega
      have e2 : b - 1 - v'.length = b - (v'.length + 1) := by omega
      have hrec := ih (b - 1) v' (by omega) (by omega) (by rw [e1, e2]; exact ht)
      subst hxy
      subst hrec
      rfl

end MPP.Solutions.Pnp425

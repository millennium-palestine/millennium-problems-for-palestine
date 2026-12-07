import Mathlib

namespace MPP.Solutions.Pnp426

-- single-stack injectivity (the content of pnp-425), restated here so that this file stands alone
theorem key : ∀ (b : ℕ) (u v : List Bool), u.length ≤ b → v.length ≤ b →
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

theorem main : ∀ (b : ℕ) (us vs : List (List Bool)), (∀ u ∈ us, u.length ≤ b) → (∀ v ∈ vs, v.length ≤ b) →
    us.flatMap (fun u => u ++ true :: List.replicate (b - u.length) false) =
      vs.flatMap (fun v => v ++ true :: List.replicate (b - v.length) false) → us = vs := by
  intro b us
  induction us with
  | nil =>
    intro vs _ _ h
    cases vs with
    | nil => rfl
    | cons v vs' =>
      have h2 := congrArg List.length h
      simp only [List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append,
        List.length_cons, List.length_replicate] at h2
      omega
  | cons u us ih =>
    intro vs hu hv h
    cases vs with
    | nil =>
      have h2 := congrArg List.length h
      simp only [List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append,
        List.length_cons, List.length_replicate] at h2
      omega
    | cons v vs' =>
      simp only [List.flatMap_cons] at h
      have hu' : u.length ≤ b := hu u (by simp)
      have hv' : v.length ≤ b := hv v (by simp)
      have hlen : (u ++ true :: List.replicate (b - u.length) false).length =
          (v ++ true :: List.replicate (b - v.length) false).length := by
        simp only [List.length_append, List.length_cons, List.length_replicate]
        omega
      obtain ⟨hcode, hrest⟩ := List.append_inj h hlen
      have huv := key b u v hu' hv' hcode
      have hus := ih vs' (fun w hw => hu w (by simp [hw])) (fun w hw => hv w (by simp [hw])) hrest
      subst huv
      subst hus
      rfl

end MPP.Solutions.Pnp426

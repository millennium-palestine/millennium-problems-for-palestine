import Mathlib

namespace MPP.Solutions.Pnp427

theorem main : ∀ (b : ℕ) (us : List (List Bool)), (∀ u ∈ us, u.length ≤ b) →
    (us.flatMap (fun u => u ++ true :: List.replicate (b - u.length) false)).length = us.length * (b + 1) := by
  intro b us
  induction us with
  | nil =>
    intro _
    simp
  | cons u us ih =>
    intro h
    have hu : u.length ≤ b := h u (by simp)
    have hus : ∀ w ∈ us, w.length ≤ b := fun w hw => h w (by simp [hw])
    have hl : (u ++ true :: List.replicate (b - u.length) false).length = b + 1 := by
      simp only [List.length_append, List.length_cons, List.length_replicate]
      omega
    simp only [List.flatMap_cons]
    rw [List.length_append, hl, ih hus, List.length_cons]
    ring

end MPP.Solutions.Pnp427

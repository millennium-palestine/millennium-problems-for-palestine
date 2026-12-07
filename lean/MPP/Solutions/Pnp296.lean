import Mathlib
import MPP.Defs.PvsNP
import MPP.Solutions.Pnp005

namespace MPP.Solutions.Pnp296

open MPP.PvsNP

theorem pair_nil_eq' (w : List Bool) : pair [] w = false :: true :: w := by
  simp [pair]

theorem pair_cons_eq' (b : Bool) (x w : List Bool) :
    pair (b :: x) w = b :: b :: pair x w := by
  simp [pair]

theorem pair_append_nil (x R : List Bool) : pair x [] ++ R = pair x R := by
  induction x with
  | nil => simp [pair_nil_eq']
  | cons b x ih => simp [pair_cons_eq', ih]

theorem pair_ne_nil (u : List Bool) : pair u [] ≠ [] := by
  cases u with
  | nil => rw [pair_nil_eq']; simp
  | cons b x => rw [pair_cons_eq']; simp

theorem main : ∀ s t : List (List Bool),
    s.flatMap (fun v => pair v []) = t.flatMap (fun v => pair v []) → s = t := by
  intro s
  induction s with
  | nil =>
    intro t h
    cases t with
    | nil => rfl
    | cons u t' =>
      simp only [List.flatMap_nil, List.flatMap_cons] at h
      exact absurd (List.append_eq_nil_iff.mp h.symm).1 (pair_ne_nil u)
  | cons u s' ih =>
    intro t h
    cases t with
    | nil =>
      simp only [List.flatMap_nil, List.flatMap_cons] at h
      exact absurd (List.append_eq_nil_iff.mp h).1 (pair_ne_nil u)
    | cons w t' =>
      simp only [List.flatMap_cons] at h
      rw [pair_append_nil, pair_append_nil] at h
      obtain ⟨hu, hR⟩ := MPP.Solutions.Pnp005.main u _ w _ h
      rw [hu, ih t' hR]

end MPP.Solutions.Pnp296

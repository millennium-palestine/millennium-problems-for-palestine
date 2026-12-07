import Mathlib
import MPP.Defs.PvsNP

namespace MPP.Solutions.Pnp297

open MPP.PvsNP

theorem pair_nil_eq' (w : List Bool) : pair [] w = false :: true :: w := by
  simp [pair]

theorem pair_cons_eq' (b : Bool) (x w : List Bool) :
    pair (b :: x) w = b :: b :: pair x w := by
  simp [pair]

theorem pair_nil_length (u : List Bool) : (pair u []).length = 2 * u.length + 2 := by
  induction u with
  | nil =>
    rw [pair_nil_eq']
    simp
  | cons b x ih =>
    rw [pair_cons_eq']
    simp only [List.length_cons]
    omega

theorem main : ∀ s : List (List Bool),
    (s.flatMap (fun v => pair v [])).length = 2 * s.length + 2 * (s.map List.length).sum := by
  intro s
  induction s with
  | nil => simp
  | cons u s' ih =>
    have e := pair_nil_length u
    simp only [List.flatMap_cons, List.length_append]
    rw [e, ih]
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    ring

end MPP.Solutions.Pnp297

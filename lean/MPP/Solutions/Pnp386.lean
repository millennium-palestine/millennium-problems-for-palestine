import Mathlib

namespace MPP.Solutions.Pnp386

theorem main : ∀ (k : ℕ) (s w : List Bool), s.length ≤ 1 →
    (List.replicate (k + 1) [true, true]).flatten.foldl (fun (st : List Bool × List Bool × Option Bool) (b : Bool) =>
      match st.2.2 with
      | none => (st.1, st.2.1, some b)
      | some a =>
        if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
          else (st.1, st.2.1, none))
        else (if b then (st.1.headD false :: st.1, st.2.1, none)
          else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) (s, w, none)
    = ([true], w, none) := by
  have h1 : ∀ (s w : List Bool), s.length ≤ 1 →
      ([true, true] : List Bool).foldl (fun (st : List Bool × List Bool × Option Bool) (b : Bool) =>
        match st.2.2 with
        | none => (st.1, st.2.1, some b)
        | some a =>
          if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
            else (st.1, st.2.1, none))
          else (if b then (st.1.headD false :: st.1, st.2.1, none)
            else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) (s, w, none)
      = ([true], w, none) := by
    intro s w hs
    cases s with
    | nil => rfl
    | cons a t =>
      cases t with
      | nil => cases a <;> rfl
      | cons b r => simp at hs
  intro k
  induction k with
  | zero =>
    intro s w hs
    exact h1 s w hs
  | succ k ih =>
    intro s w hs
    rw [List.replicate_succ, List.flatten_cons, List.foldl_append, h1 s w hs]
    exact ih [true] w (by simp)

end MPP.Solutions.Pnp386

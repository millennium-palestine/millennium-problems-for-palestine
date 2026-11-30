import Mathlib

namespace MPP.Solutions.Pnp385

theorem main : ∀ (k : ℕ) (s w : List Bool), k + 1 ≤ s.length →
    (List.replicate k [true, true]).flatten.foldl (fun (st : List Bool × List Bool × Option Bool) (b : Bool) =>
      match st.2.2 with
      | none => (st.1, st.2.1, some b)
      | some a =>
        if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
          else (st.1, st.2.1, none))
        else (if b then (st.1.headD false :: st.1, st.2.1, none)
          else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) (s, w, none)
    = (((s.take (k + 1)).tail.foldl (fun (x y : Bool) => !(x && y)) (s.headD false)) :: s.drop (k + 1), w, none) := by
  intro k
  induction k with
  | zero =>
    intro s w h
    cases s with
    | nil => simp at h
    | cons a t => simp
  | succ k ih =>
    intro s w h
    cases s with
    | nil => simp at h
    | cons a t =>
      cases t with
      | nil => simp at h
      | cons b r =>
        have h1 : ([true, true] : List Bool).foldl (fun (st : List Bool × List Bool × Option Bool) (c : Bool) =>
            match st.2.2 with
            | none => (st.1, st.2.1, some c)
            | some d =>
              if d then (if c then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
                else (st.1, st.2.1, none))
              else (if c then (st.1.headD false :: st.1, st.2.1, none)
                else (st.2.1.headD false :: st.1, st.2.1.drop 1, none)))
            (a :: b :: r, w, none) = ((!(a && b)) :: r, w, none) := by
          rfl
        rw [List.replicate_succ, List.flatten_cons, List.foldl_append, h1]
        rw [ih ((!(a && b)) :: r) w (by simp only [List.length_cons] at h ⊢; omega)]
        simp [List.take_succ_cons, List.drop_succ_cons, List.foldl_cons]

end MPP.Solutions.Pnp385

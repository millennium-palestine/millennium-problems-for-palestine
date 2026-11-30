import Mathlib

namespace MPP.Solutions.Pnp376

theorem main : let step := fun (st : List Bool × List Bool × Option Bool) (c : Bool) =>
    match st.2.2 with
    | none => (st.1, st.2.1, some c)
    | some d =>
      if d then (if c then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
        else (st.1, st.2.1, none))
      else (if c then (st.1.headD false :: st.1, st.2.1, none)
        else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))
    ∀ (w : List Bool) (x : Bool) (t : List Bool),
      (List.replicate w.length [false, false, true, true, false, true, true, true]).flatten.foldl step
          ((x :: t), w, none)
        = (((w.foldl (fun (a b : Bool) => a && b) x) :: t), [], none) := by
  intro step w
  induction w with
  | nil => intro x t; rfl
  | cons b w ih =>
    intro x t
    have blk : [false, false, true, true, false, true, true, true].foldl step
        ((x :: t), b :: w, none) = ((b && x) :: t, w, none) := by
      cases x <;> cases b <;> rfl
    rw [List.length_cons, List.replicate_succ, List.flatten_cons, List.foldl_append, blk, ih]
    rw [List.foldl_cons, Bool.and_comm]

end MPP.Solutions.Pnp376

import Mathlib

namespace MPP.Solutions.Pnp411

theorem main : ∀ p q : Bool, ([false, false, false, true, true, true, false, false, false, true, true, true, true, true].foldl (fun (st : List Bool × List Bool × Option Bool) (b : Bool) =>
    match st.2.2 with
    | none => (st.1, st.2.1, some b)
    | some a =>
      if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
        else (st.1, st.2.1, none))
      else (if b then (st.1.headD false :: st.1, st.2.1, none)
        else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) ([], [p, q], none)).1.headD false = (p || q) := by
  decide

end MPP.Solutions.Pnp411

import Mathlib

namespace MPP.Solutions.Pnp383

theorem main : ∀ (k : ℕ) (s w : List Bool),
    (List.replicate k [false, true]).flatten.foldl (fun (st : List Bool × List Bool × Option Bool) (b : Bool) =>
      match st.2.2 with
      | none => (st.1, st.2.1, some b)
      | some a =>
        if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
          else (st.1, st.2.1, none))
        else (if b then (st.1.headD false :: st.1, st.2.1, none)
          else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) (s, w, none)
    = (List.replicate k (s.headD false) ++ s, w, none) := by
  intro k
  induction k with
  | zero => intro s w; simp
  | succ k ih =>
    intro s w
    rw [List.replicate_succ, List.flatten_cons, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, Bool.false_eq_true, ↓reduceIte, List.headD_cons]
    rw [ih]
    simp only [List.headD_cons]
    rw [List.replicate_succ', List.append_assoc, List.singleton_append]

end MPP.Solutions.Pnp383

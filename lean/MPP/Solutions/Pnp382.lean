import Mathlib

namespace MPP.Solutions.Pnp382

theorem main : ∀ (k : ℕ) (s w : List Bool),
    (List.replicate (2 * k) false).foldl (fun (st : List Bool × List Bool × Option Bool) (b : Bool) =>
      match st.2.2 with
      | none => (st.1, st.2.1, some b)
      | some a =>
        if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
          else (st.1, st.2.1, none))
        else (if b then (st.1.headD false :: st.1, st.2.1, none)
          else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) (s, w, none)
    = ((((w ++ List.replicate k false).take k).reverse ++ s), w.drop k, none) := by
  intro k
  induction k with
  | zero => intro s w; simp
  | succ k ih =>
    intro s w
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, List.replicate_succ, List.replicate_succ,
      List.foldl_cons, List.foldl_cons]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ih]
    rcases w with _ | ⟨a, t⟩
    · simp only [List.nil_append, List.drop_nil, List.headD_nil, List.take_replicate]
      simp only [Nat.min_self, List.reverse_replicate]
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    · have hX : (t ++ List.replicate (k + 1) false).take k = (t ++ List.replicate k false).take k := by
        rw [List.take_append, List.take_append, List.take_replicate, List.take_replicate]
        congr 2
        omega
      simp [hX, List.take_succ_cons, List.reverse_cons]

end MPP.Solutions.Pnp382

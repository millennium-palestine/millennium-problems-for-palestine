import Mathlib

namespace MPP.Solutions.Pnp368

theorem consume :
    ∀ (F : List Bool × List Bool × Option Bool → Bool → List Bool × List Bool × Option Bool),
    F = (fun st b => match st.2.2 with
      | none => (st.1, st.2.1, some b)
      | some a =>
        if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
          else (st.1, st.2.1, none))
        else (if b then (st.1.headD false :: st.1, st.2.1, none)
          else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) →
    ∀ (p : List (Bool × Bool)) (s w : List Bool),
      ∃ s' : List Bool,
        (p.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F (s, w, none) =
          (s', w.drop (p.countP fun q : Bool × Bool => !q.1 && !q.2), none) := by
  intro F hF p
  subst hF
  induction p with
  | nil => intro s w; exact ⟨s, by simp⟩
  | cons r rest ih =>
    intro s w
    obtain ⟨a, c⟩ := r
    cases a <;> cases c <;> simp only [List.flatMap_cons, List.cons_append, List.nil_append,
      List.foldl_cons, List.countP_cons, Bool.false_eq_true, ↓reduceIte]
    · obtain ⟨s', h⟩ := ih (w.headD false :: s) (List.drop 1 w)
      exact ⟨s', by rw [h]; simp [add_comm]⟩
    · obtain ⟨s', h⟩ := ih (s.headD false :: s) w
      exact ⟨s', by rw [h]; simp⟩
    · obtain ⟨s', h⟩ := ih s w
      exact ⟨s', by rw [h]; simp⟩
    · obtain ⟨s', h⟩ := ih ((!(s.headD false && (List.drop 1 s).headD false)) :: List.drop 2 s) w
      exact ⟨s', by rw [h]; simp⟩

theorem main :
    ∀ (F : List Bool × List Bool × Option Bool → Bool → List Bool × List Bool × Option Bool),
    F = (fun st b => match st.2.2 with
      | none => (st.1, st.2.1, some b)
      | some a =>
        if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
          else (st.1, st.2.1, none))
        else (if b then (st.1.headD false :: st.1, st.2.1, none)
          else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) →
    ∀ (A B : List (Bool × Bool)) (s wA wB : List Bool),
      wA.length = A.countP (fun q : Bool × Bool => !q.1 && !q.2) →
      ∃ s1 : List Bool,
        (A.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F (s, wA ++ wB, none) = (s1, wB, none) ∧
        ((A ++ B).flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F (s, wA ++ wB, none) =
          (B.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F (s1, wB, none) := by
  intro F hF A B s wA wB hlen
  obtain ⟨s1, h1⟩ := consume F hF A s (wA ++ wB)
  rw [List.drop_left' hlen] at h1
  refine ⟨s1, h1, ?_⟩
  rw [List.flatMap_append, List.foldl_append, h1]

end MPP.Solutions.Pnp368

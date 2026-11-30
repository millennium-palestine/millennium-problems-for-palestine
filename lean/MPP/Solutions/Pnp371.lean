import Mathlib

namespace MPP.Solutions.Pnp371

-- The witness is consumed by the leaf pairs only: the fold of a pair list leaves the
-- witness advanced by its leaf count, whatever the stack is.
theorem witness_drop : ∀ (F : List Bool × List Bool × Option Bool → Bool → List Bool × List Bool × Option Bool),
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
  induction p with
  | nil => intro s w; exact ⟨s, by simp⟩
  | cons r p ih =>
    intro s w
    obtain ⟨a, c⟩ := r
    have hfl : (((a, c) :: p).flatMap fun r : Bool × Bool => [r.1, r.2]) =
        [a, c] ++ p.flatMap fun r : Bool × Bool => [r.1, r.2] := by
      simp
    rw [hfl, List.foldl_append]
    cases a <;> cases c
    · have e : ([false, false].foldl F (s, w, none)) = (w.headD false :: s, w.drop 1, none) := by
        rw [hF]; simp
      rw [e]
      obtain ⟨s', hs'⟩ := ih (w.headD false :: s) (w.drop 1)
      refine ⟨s', ?_⟩
      rw [hs', List.drop_drop]
      simp [Nat.add_comm]
    · have e : ([false, true].foldl F (s, w, none)) = (s.headD false :: s, w, none) := by
        rw [hF]; simp
      rw [e]
      obtain ⟨s', hs'⟩ := ih (s.headD false :: s) w
      exact ⟨s', by rw [hs']; simp⟩
    · have e : ([true, false].foldl F (s, w, none)) = (s, w, none) := by
        rw [hF]; simp
      rw [e]
      obtain ⟨s', hs'⟩ := ih s w
      exact ⟨s', by rw [hs']; simp⟩
    · have e : ([true, true].foldl F (s, w, none)) =
          ((!(s.headD false && (s.drop 1).headD false)) :: s.drop 2, w, none) := by
        rw [hF]; simp
      rw [e]
      obtain ⟨s', hs'⟩ := ih ((!(s.headD false && (s.drop 1).headD false)) :: s.drop 2) w
      exact ⟨s', by rw [hs']; simp⟩

-- The fold of a concatenation of two pair lists: the second list starts from the stack
-- left by the first, with the witness advanced by the leaf count of the first.
theorem main : ∀ (F : List Bool × List Bool × Option Bool → Bool → List Bool × List Bool × Option Bool),
    F = (fun st b => match st.2.2 with
      | none => (st.1, st.2.1, some b)
      | some a =>
        if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
          else (st.1, st.2.1, none))
        else (if b then (st.1.headD false :: st.1, st.2.1, none)
          else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) →
    ∀ (p q : List (Bool × Bool)) (s w : List Bool),
      ((p ++ q).flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F (s, w, none) =
        (q.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F
          (((p.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F (s, w, none)).1,
            w.drop (p.countP fun q : Bool × Bool => !q.1 && !q.2), none) := by
  intro F hF p q s w
  obtain ⟨S, hS⟩ := witness_drop F hF p s w
  rw [List.flatMap_append, List.foldl_append, hS]

end MPP.Solutions.Pnp371

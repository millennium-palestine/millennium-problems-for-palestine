import Mathlib

namespace MPP.Solutions.Pnp372

-- The witness is consumed by the leaf pairs only: a pair list leaves the witness advanced
-- by its leaf count, the option flag back at none, and some stack.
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

-- The fold of a list of pair blocks is the iterated fold of the blocks, each block started
-- from the stack and the witness left by the previous one, with the option flag reset to none.
theorem main : ∀ (F : List Bool × List Bool × Option Bool → Bool → List Bool × List Bool × Option Bool),
    F = (fun st b => match st.2.2 with
      | none => (st.1, st.2.1, some b)
      | some a =>
        if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
          else (st.1, st.2.1, none))
        else (if b then (st.1.headD false :: st.1, st.2.1, none)
          else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) →
    ∀ (L : List (List (Bool × Bool))) (s w : List Bool),
      (L.flatMap fun p : List (Bool × Bool) => p.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F (s, w, none) =
        L.foldl (fun (st : List Bool × List Bool × Option Bool) (p : List (Bool × Bool)) =>
          (p.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F (st.1, st.2.1, none)) (s, w, none) := by
  intro F hF L
  have key : ∀ (L : List (List (Bool × Bool))) (st : List Bool × List Bool × Option Bool),
      st.2.2 = none →
      (L.flatMap fun p : List (Bool × Bool) => p.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F st =
        L.foldl (fun (st : List Bool × List Bool × Option Bool) (p : List (Bool × Bool)) =>
          (p.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F (st.1, st.2.1, none)) st := by
    intro L
    induction L with
    | nil => intro st _; simp
    | cons p L ih =>
      rintro ⟨s, w, o⟩ ho
      change o = none at ho
      subst ho
      obtain ⟨s', hs'⟩ := witness_drop F hF p s w
      rw [List.flatMap_cons, List.foldl_append, List.foldl_cons]
      dsimp only
      rw [hs']
      exact ih _ rfl
  intro s w
  exact key L (s, w, none) rfl

end MPP.Solutions.Pnp372

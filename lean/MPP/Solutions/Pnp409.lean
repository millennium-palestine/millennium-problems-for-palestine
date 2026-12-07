import Mathlib

namespace MPP.Solutions.Pnp409

/-- One instruction step of the fold in the statement: the state is
(top stack, second stack, pending bit). -/
def pstep (st : List Bool × List Bool × Option Bool) (b : Bool) :
    List Bool × List Bool × Option Bool :=
  match st.2.2 with
  | none => (st.1, st.2.1, some b)
  | some a =>
    if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
      else (st.1, st.2.1, none))
    else (if b then (st.1.headD false :: st.1, st.2.1, none)
      else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))

/-- One step adds at most one cell to the top stack. -/
theorem pstep_len (st : List Bool × List Bool × Option Bool) (b : Bool) :
    (pstep st b).1.length ≤ st.1.length + 1 := by
  obtain ⟨s1, s2, pend⟩ := st
  cases pend with
  | none => simp [pstep]
  | some a =>
    cases a <;> cases b <;> simp [pstep] <;> omega

theorem foldl_len : ∀ (prog : List Bool) (st : List Bool × List Bool × Option Bool),
    (prog.foldl pstep st).1.length ≤ st.1.length + prog.length
  | [], st => by simp
  | b :: rest, st => by
    have h1 := foldl_len rest (pstep st b)
    have h2 := pstep_len st b
    simp only [List.foldl_cons, List.length_cons]
    omega

theorem main : ∀ (prog w : List Bool),
    (prog.foldl (fun (st : List Bool × List Bool × Option Bool) (b : Bool) =>
      match st.2.2 with
      | none => (st.1, st.2.1, some b)
      | some a =>
        if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
          else (st.1, st.2.1, none))
        else (if b then (st.1.headD false :: st.1, st.2.1, none)
          else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) ([], w, none)).1.length ≤ prog.length := by
  intro prog w
  have h : (prog.foldl pstep ([], w, none)).1.length ≤ prog.length := by
    simpa using foldl_len prog ([], w, none)
  exact h

end MPP.Solutions.Pnp409

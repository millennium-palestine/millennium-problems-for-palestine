import Mathlib

namespace MPP.Solutions.Pnp410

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

/-- One step toggles the pending slot between empty and full. -/
theorem pstep_pend (st : List Bool × List Bool × Option Bool) (b : Bool) :
    (pstep st b).2.2 = none ↔ ¬ (st.2.2 = none) := by
  obtain ⟨s1, s2, pend⟩ := st
  cases pend with
  | none => simp [pstep]
  | some a => cases a <;> cases b <;> simp [pstep]

theorem pend_iff : ∀ (prog : List Bool) (st : List Bool × List Bool × Option Bool),
    (prog.foldl pstep st).2.2 = none ↔ (st.2.2 = none ↔ prog.length % 2 = 0)
  | [], st => by simp
  | b :: rest, st => by
    rw [List.foldl_cons, pend_iff rest (pstep st b), pstep_pend st b]
    simp only [List.length_cons]
    have hmod : (rest.length + 1) % 2 = 0 ↔ ¬ (rest.length % 2 = 0) := by omega
    rw [hmod]
    tauto

theorem main : ∀ (prog w : List Bool),
    (prog.foldl (fun (st : List Bool × List Bool × Option Bool) (b : Bool) =>
      match st.2.2 with
      | none => (st.1, st.2.1, some b)
      | some a =>
        if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
          else (st.1, st.2.1, none))
        else (if b then (st.1.headD false :: st.1, st.2.1, none)
          else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) ([], w, none)).2.2 = none
      ↔ prog.length % 2 = 0 := by
  intro prog w
  refine (pend_iff prog ([], w, none)).trans ?_
  simp

end MPP.Solutions.Pnp410

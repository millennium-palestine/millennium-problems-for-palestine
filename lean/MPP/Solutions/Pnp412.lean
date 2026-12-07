import Mathlib

namespace MPP.Solutions.Pnp412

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

/-- All binary lists of length at most `n`. -/
def progsUpTo : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => [[]] ++ (progsUpTo n).flatMap fun p => [true :: p, false :: p]

theorem mem_progsUpTo : ∀ (n : Nat) (p : List Bool), p.length ≤ n → p ∈ progsUpTo n
  | 0, p, h => by
    have : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp [progsUpTo]
  | n + 1, [], _ => by simp [progsUpTo]
  | n + 1, b :: q, h => by
    have hq : q ∈ progsUpTo n := mem_progsUpTo n q (by simp at h; omega)
    simp only [progsUpTo, List.mem_append, List.mem_flatMap]
    right
    exact ⟨q, hq, by cases b <;> simp⟩

set_option maxRecDepth 100000 in
theorem no_short_xor : ∀ p ∈ progsUpTo 8, ¬ ∀ a b : Bool,
    (p.foldl pstep ([], [a, b], none)).1.headD false = (a != b) := by
  decide

theorem main : ¬ ∃ prog : List Bool, prog.length ≤ 8 ∧ ∀ a b : Bool,
    (prog.foldl (fun (st : List Bool × List Bool × Option Bool) (b : Bool) =>
      match st.2.2 with
      | none => (st.1, st.2.1, some b)
      | some a =>
        if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
          else (st.1, st.2.1, none))
        else (if b then (st.1.headD false :: st.1, st.2.1, none)
          else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) ([], [a, b], none)).1.headD false = (a != b) := by
  rintro ⟨prog, hlen, h⟩
  exact no_short_xor prog (mem_progsUpTo 8 prog hlen) h

end MPP.Solutions.Pnp412

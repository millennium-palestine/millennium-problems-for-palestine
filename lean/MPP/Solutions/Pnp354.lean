import Mathlib

namespace MPP.Solutions.Pnp354

/-- The height change of a pair of bits: `-1` for `(true, true)`, `0` for `(true, false)`, `+1`
when the first bit is `false`. -/
def pHeight (r : Bool × Bool) : ℤ := if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1

/-- One pair of bits on the stack `stk` with witness `w`, with no pending bit. -/
def pstep (stk w : List Bool) (a b : Bool) : List Bool × List Bool :=
  match a, b with
  | true, true => ((!(stk.headD false && (stk.drop 1).headD false)) :: stk.drop 2, w)
  | true, false => (stk, w)
  | false, true => (stk.headD false :: stk, w)
  | false, false => (w.headD false :: stk, w.drop 1)

/-- The pair-level step on the stack and the witness. -/
def G (s : List Bool × List Bool) (r : Bool × Bool) : List Bool × List Bool :=
  pstep s.1 s.2 r.1 r.2

theorem pstep_ne (stk w : List Bool) (a b : Bool) (h : stk ≠ []) :
    (pstep stk w a b).1 ≠ [] := by
  obtain ⟨x, rest, rfl⟩ := List.exists_cons_of_ne_nil h
  cases a <;> cases b <;> simp [pstep]

theorem pstep_len (stk w : List Bool) (a b : Bool) (h : stk ≠ []) :
    ((pstep stk w a b).1.length : ℤ) ≥ stk.length + pHeight (a, b) := by
  obtain ⟨x, rest, rfl⟩ := List.exists_cons_of_ne_nil h
  cases a <;> cases b <;> simp [pstep, pHeight]
  all_goals omega

theorem fold_bound (q : List (Bool × Bool)) :
    ∀ s : List Bool × List Bool, s.1 ≠ [] →
      (q.foldl G s).1 ≠ [] ∧ ((q.foldl G s).1.length : ℤ) ≥ s.1.length + (q.map pHeight).sum := by
  induction q with
  | nil =>
    intro s hs
    exact ⟨hs, by simp⟩
  | cons r q ih =>
    intro s hs
    have hG : (G s r).1 ≠ [] := pstep_ne s.1 s.2 r.1 r.2 hs
    have h1 : (((G s r).1.length : ℕ) : ℤ) ≥ s.1.length + pHeight r :=
      pstep_len s.1 s.2 r.1 r.2 hs
    obtain ⟨h2a, h2b⟩ := ih (G s r) hG
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    exact ⟨h2a, by linarith⟩

theorem F_pair (F : List Bool × List Bool × Option Bool → Bool → List Bool × List Bool × Option Bool)
    (hF : F = fun (st : List Bool × List Bool × Option Bool) (b : Bool) =>
      match st.2.2 with
      | none => (st.1, st.2.1, some b)
      | some a =>
        if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2,
            st.2.1, none) else (st.1, st.2.1, none))
        else (if b then (st.1.headD false :: st.1, st.2.1, none)
          else (st.2.1.headD false :: st.1, st.2.1.drop 1, none)))
    (stk w : List Bool) (a b : Bool) :
    F (F (stk, w, none) a) b = ((pstep stk w a b).1, (pstep stk w a b).2, none) := by
  subst hF
  cases a <;> cases b <;> rfl

theorem flat_fold (F : List Bool × List Bool × Option Bool → Bool → List Bool × List Bool × Option Bool)
    (hF : F = fun (st : List Bool × List Bool × Option Bool) (b : Bool) =>
      match st.2.2 with
      | none => (st.1, st.2.1, some b)
      | some a =>
        if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2,
            st.2.1, none) else (st.1, st.2.1, none))
        else (if b then (st.1.headD false :: st.1, st.2.1, none)
          else (st.2.1.headD false :: st.1, st.2.1.drop 1, none)))
    (q : List (Bool × Bool)) : ∀ (stk w : List Bool),
      (q.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F (stk, w, none) =
        ((q.foldl G (stk, w)).1, (q.foldl G (stk, w)).2, none) := by
  induction q with
  | nil => intro stk w; rfl
  | cons r q ih =>
    intro stk w
    simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [F_pair F hF stk w r.1 r.2, ih]
    rfl

theorem main : ∀ F : List Bool × List Bool × Option Bool → Bool → List Bool × List Bool × Option Bool,
    F = (fun (st : List Bool × List Bool × Option Bool) (b : Bool) =>
      match st.2.2 with
      | none => (st.1, st.2.1, some b)
      | some a =>
        if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2,
            st.2.1, none) else (st.1, st.2.1, none))
        else (if b then (st.1.headD false :: st.1, st.2.1, none)
          else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) →
    ∀ q : List (Bool × Bool), (q.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).sum = 0 →
    ∀ (v g : Bool) (w w' : List Bool), (q.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F ([v], w, none) = ([g], w', none) →
    ∀ j, j ≤ q.length → 0 ≤ ((q.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).take j).sum := by
  intro F hF q hsum v g w w' hfold j hj
  have hfold' := flat_fold F hF q [v] w
  rw [hfold'] at hfold
  have hg : (q.foldl G ([v], w)).1 = [g] := by
    have := congrArg (fun x => x.1) hfold
    simpa using this
  have hsplit : q.foldl G ([v], w) = (q.drop j).foldl G ((q.take j).foldl G ([v], w)) := by
    conv_lhs => rw [← List.take_append_drop j q]
    rw [List.foldl_append]
  have hs : (q.map pHeight).sum = 0 := hsum
  have hsum2 : ((q.take j).map pHeight).sum + ((q.drop j).map pHeight).sum = 0 := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
    exact hs
  have hfin : (((q.drop j).foldl G ((q.take j).foldl G ([v], w))).1.length : ℤ) = 1 := by
    rw [← hsplit, hg]
    simp
  have hmid := fold_bound (q.take j) ([v], w) (by simp)
  have hend := fold_bound (q.drop j) ((q.take j).foldl G ([v], w)) hmid.1
  have hpos : 1 ≤ ((q.take j).foldl G ([v], w)).1.length :=
    List.length_pos_of_ne_nil hmid.1
  have hpos' : (1 : ℤ) ≤ (((q.take j).foldl G ([v], w)).1.length : ℤ) := by
    exact_mod_cast hpos
  have hA : (((q.take j).foldl G ([v], w)).1.length : ℤ) ≥ 1 + ((q.take j).map pHeight).sum := by
    have h := hmid.2
    simpa using h
  have hB := hend.2
  rw [hfin] at hB
  have key : ((q.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).take j).sum =
      ((q.take j).map pHeight).sum := by
    rw [List.map_take]
    rfl
  rw [key]
  linarith

end MPP.Solutions.Pnp354

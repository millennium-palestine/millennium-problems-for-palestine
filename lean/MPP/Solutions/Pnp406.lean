import Mathlib

namespace MPP.Solutions.Pnp406

abbrev FState := List Bool × List Bool × Option Bool

def stepF (st : FState) (b : Bool) : FState :=
  match st.2.2 with
  | none => (st.1, st.2.1, some b)
  | some a =>
    if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
      else (st.1, st.2.1, none))
    else (if b then (st.1.headD false :: st.1, st.2.1, none)
      else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))

def RelF (s t : FState) : Prop :=
  s.1 = t.1 ∧ s.2.2 = t.2.2 ∧ ∀ i : Nat, s.2.1.getD i false = t.2.1.getD i false

theorem getD_zero_eq (l1 l2 : List Bool) (h : ∀ i : Nat, l1.getD i false = l2.getD i false) :
    l1.headD false = l2.headD false := by
  have := h 0
  cases l1 <;> cases l2 <;> simp_all

theorem relF_drop (s t : FState) (h : RelF s t) :
    ∀ i : Nat, (s.2.1.drop 1).getD i false = (t.2.1.drop 1).getD i false := by
  intro i
  have := h.2.2 (i + 1)
  simpa [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm] using this

theorem stepF_rel (s t : FState) (b : Bool) (h : RelF s t) : RelF (stepF s b) (stepF t b) := by
  obtain ⟨h1, h2, h3⟩ := h
  have h0 : s.2.1.headD false = t.2.1.headD false := getD_zero_eq _ _ h3
  have hd := relF_drop s t ⟨h1, h2, h3⟩
  unfold stepF
  rcases hs : s.2.2 with _ | a
  · have ht : t.2.2 = none := by rw [← h2, hs]
    simp only [ht]
    exact ⟨h1, rfl, h3⟩
  · have ht : t.2.2 = some a := by rw [← h2, hs]
    simp only [ht]
    cases a <;> cases b <;> simp_all [RelF]

theorem foldF_rel (prog : List Bool) : ∀ s t : FState, RelF s t →
    RelF (prog.foldl stepF s) (prog.foldl stepF t) := by
  induction prog with
  | nil => intro s t h; simpa using h
  | cons b p ih =>
    intro s t h
    simp only [List.foldl_cons]
    exact ih _ _ (stepF_rel s t b h)

theorem main : ∀ (prog w : List Bool) (k : Nat),
    (prog.foldl (fun (st : List Bool × List Bool × Option Bool) (b : Bool) =>
      match st.2.2 with
      | none => (st.1, st.2.1, some b)
      | some a =>
        if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
          else (st.1, st.2.1, none))
        else (if b then (st.1.headD false :: st.1, st.2.1, none)
          else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) ([], w, none)).1 =
    (prog.foldl (fun (st : List Bool × List Bool × Option Bool) (b : Bool) =>
      match st.2.2 with
      | none => (st.1, st.2.1, some b)
      | some a =>
        if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
          else (st.1, st.2.1, none))
        else (if b then (st.1.headD false :: st.1, st.2.1, none)
          else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) ([], w ++ List.replicate k false, none)).1 := by
  intro prog w k
  have hw : ∀ i : Nat, w.getD i false = (w ++ List.replicate k false).getD i false := by
    intro i
    by_cases hi : i < w.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, hi]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_append, hi, List.getElem?_replicate]
      split <;> simp
  exact (foldF_rel prog ([], w, none) ([], w ++ List.replicate k false, none) ⟨rfl, rfl, hw⟩).1

end MPP.Solutions.Pnp406

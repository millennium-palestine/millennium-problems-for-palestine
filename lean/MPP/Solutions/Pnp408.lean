import Mathlib

namespace MPP.Solutions.Pnp408

abbrev FState := List Bool × List Bool × Option Bool

def stepF (st : FState) (b : Bool) : FState :=
  match st.2.2 with
  | none => (st.1, st.2.1, some b)
  | some a =>
    if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
      else (st.1, st.2.1, none))
    else (if b then (st.1.headD false :: st.1, st.2.1, none)
      else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))

def IF (p : List Bool) (s t : FState) : Prop :=
  s.1 = t.1 ∧ s.2.2 = t.2.2 ∧ ∀ i : Nat, i < p.length → s.2.1.getD i false = t.2.1.getD i false

theorem getD_zero_eq' (l1 l2 : List Bool) (h : l1.getD 0 false = l2.getD 0 false) :
    l1.headD false = l2.headD false := by
  cases l1 <;> cases l2 <;> simp_all

theorem stepI (b : Bool) (rest : List Bool) (s t : FState) (h : IF (b :: rest) s t) :
    IF rest (stepF s b) (stepF t b) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hl : ∀ i : Nat, i < rest.length → s.2.1.getD i false = t.2.1.getD i false :=
    fun i hi => h3 i (by simp; omega)
  have h0 : s.2.1.headD false = t.2.1.headD false :=
    getD_zero_eq' _ _ (h3 0 (by simp))
  have hd : ∀ i : Nat, i < rest.length → (s.2.1.drop 1).getD i false = (t.2.1.drop 1).getD i false := by
    intro i hi
    have := h3 (i + 1) (by simp; omega)
    simpa [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm] using this
  unfold IF
  unfold stepF
  rcases hs : s.2.2 with _ | a
  · have ht : t.2.2 = none := by rw [← h2, hs]
    simp only [ht]
    exact ⟨h1, trivial, hl⟩
  · have ht : t.2.2 = some a := by rw [← h2, hs]
    cases a <;> cases b <;> simp only [ht, Bool.false_eq_true, ↓reduceIte]
    all_goals first
      | exact ⟨by rw [h1, h0], trivial, hd⟩
      | exact ⟨by rw [h1], trivial, hl⟩

theorem foldI (p : List Bool) : ∀ s t : FState, IF p s t → (p.foldl stepF s).1 = (p.foldl stepF t).1 := by
  induction p with
  | nil => intro s t h; exact h.1
  | cons b rest ih =>
    intro s t h
    simp only [List.foldl_cons]
    exact ih _ _ (stepI b rest s t h)

theorem main : ∀ (prog w : List Bool),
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
          else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) ([],
        w.take prog.length ++ List.replicate (prog.length - (w.take prog.length).length) false, none)).1 := by
  intro prog w
  have hagree : ∀ i : Nat, i < prog.length →
      w.getD i false = (w.take prog.length ++ List.replicate (prog.length - (w.take prog.length).length) false).getD i false := by
    intro i hi
    by_cases hw : i < w.length
    · have hiT : i < (w.take prog.length).length := by simp [List.length_take]; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hiT, List.getElem?_take, hi, hw]
    · have hiT : ¬ i < (w.take prog.length).length := by simp [List.length_take]; omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append, hiT, dif_neg, not_false_eq_true]
      simp [List.getElem?_replicate, List.getElem?_eq_none (by omega : w.length ≤ i)]
      split <;> simp
  exact foldI prog _ _ ⟨rfl, rfl, hagree⟩

end MPP.Solutions.Pnp408

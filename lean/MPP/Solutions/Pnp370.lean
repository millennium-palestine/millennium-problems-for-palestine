import Mathlib

namespace MPP.Solutions.Pnp370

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
      List.foldl_cons, Bool.false_eq_true, ↓reduceIte]
    · obtain ⟨s', h⟩ := ih (w.headD false :: s) (List.drop 1 w)
      exact ⟨s', by rw [h]; simp [add_comm]⟩
    · obtain ⟨s', h⟩ := ih (s.headD false :: s) w
      exact ⟨s', by rw [h]; simp⟩
    · obtain ⟨s', h⟩ := ih s w
      exact ⟨s', by rw [h]; simp⟩
    · obtain ⟨s', h⟩ := ih ((!(s.headD false && (List.drop 1 s).headD false)) :: List.drop 2 s) w
      exact ⟨s', by rw [h]; simp⟩

theorem stack_prefix :
    ∀ (F : List Bool × List Bool × Option Bool → Bool → List Bool × List Bool × Option Bool),
    F = (fun st b => match st.2.2 with
      | none => (st.1, st.2.1, some b)
      | some a =>
        if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
          else (st.1, st.2.1, none))
        else (if b then (st.1.headD false :: st.1, st.2.1, none)
          else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) →
    ∀ (p : List (Bool × Bool)) (s w w' : List Bool),
      (∀ i, i < p.countP (fun q : Bool × Bool => !q.1 && !q.2) → w.getD i false = w'.getD i false) →
      ((p.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F (s, w, none)).1 =
        ((p.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F (s, w', none)).1 := by
  intro F hF p
  subst hF
  induction p with
  | nil => intro s w w' _; simp
  | cons r rest ih =>
    intro s w w' hag
    obtain ⟨a, c⟩ := r
    cases a <;> cases c <;> simp only [List.flatMap_cons, List.cons_append, List.nil_append,
      List.foldl_cons, Bool.false_eq_true, ↓reduceIte]
    · have e : w.headD false = w'.headD false := by
        have h0 := hag 0 (by simp)
        cases w <;> cases w' <;> simp_all
      rw [e]
      exact ih _ _ _ (fun i hi => by
        have h1 := hag (i + 1) (by simp; omega)
        cases w <;> cases w' <;> simp_all [List.getD_eq_getElem?_getD])
    · exact ih _ _ _ (fun i hi => hag i (by simp; omega))
    · exact ih _ _ _ (fun i hi => hag i (by simp; omega))
    · exact ih _ _ _ (fun i hi => hag i (by simp; omega))

theorem split :
    ∀ (F : List Bool × List Bool × Option Bool → Bool → List Bool × List Bool × Option Bool),
    F = (fun st b => match st.2.2 with
      | none => (st.1, st.2.1, some b)
      | some a =>
        if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
          else (st.1, st.2.1, none))
        else (if b then (st.1.headD false :: st.1, st.2.1, none)
          else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) →
    ∀ (A B : List (Bool × Bool)) (s : List Bool) (Q : List Bool → Prop),
      (∃ W : List Bool, W.length ≤ A.countP (fun q : Bool × Bool => !q.1 && !q.2) + B.countP (fun q : Bool × Bool => !q.1 && !q.2) ∧
        Q (((A ++ B).flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F (s, W, none)).1) ↔
      (∃ wA wB : List Bool, wA.length = A.countP (fun q : Bool × Bool => !q.1 && !q.2) ∧
        wB.length ≤ B.countP (fun q : Bool × Bool => !q.1 && !q.2) ∧
        Q ((B.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F
          (((A.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F (s, wA, none)).1, wB, none)).1) := by
  intro F hF A B s Q
  constructor
  · rintro ⟨W, hW, hQ⟩
    obtain ⟨sA, hA⟩ := consume F hF A s W
    have hfold : ((A ++ B).flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F (s, W, none) =
        (B.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F
          (sA, W.drop (A.countP fun q : Bool × Bool => !q.1 && !q.2), none) := by
      rw [List.flatMap_append, List.foldl_append, hA]
    rw [hfold] at hQ
    have hag : ∀ i, i < A.countP (fun q : Bool × Bool => !q.1 && !q.2) →
        ((W ++ List.replicate (A.countP fun q : Bool × Bool => !q.1 && !q.2) false).take
          (A.countP fun q : Bool × Bool => !q.1 && !q.2)).getD i false = W.getD i false := by
      intro i hi
      by_cases h : i < W.length
      · simp [List.getD_eq_getElem?_getD, hi, h]
      · simp [List.getD_eq_getElem?_getD, hi, h, List.getElem_append_right, List.getElem_replicate,
          Nat.not_lt.mp h]
    have hst := stack_prefix F hF A s _ W hag
    rw [hA] at hst
    refine ⟨(W ++ List.replicate (A.countP fun q : Bool × Bool => !q.1 && !q.2) false).take
      (A.countP fun q : Bool × Bool => !q.1 && !q.2), W.drop (A.countP fun q : Bool × Bool => !q.1 && !q.2),
      ?_, ?_, ?_⟩
    · simp [List.length_take]
    · simp [List.length_drop]
      omega
    · rw [hst]
      exact hQ
  · rintro ⟨wA, wB, hA_len, hB_len, hQ⟩
    obtain ⟨sX, hX⟩ := consume F hF A s (wA ++ wB)
    rw [List.drop_left' hA_len] at hX
    have hst := stack_prefix F hF A s wA (wA ++ wB) (fun i hi => by
      rw [List.getD_append _ _ _ _ (by omega)])
    rw [hX] at hst
    dsimp only at hst
    refine ⟨wA ++ wB, ?_, ?_⟩
    · rw [List.length_append, hA_len]
      omega
    · rw [List.flatMap_append, List.foldl_append, hX, ← hst]
      exact hQ

theorem stack_len :
    ∀ (F : List Bool × List Bool × Option Bool → Bool → List Bool × List Bool × Option Bool),
    F = (fun st b => match st.2.2 with
      | none => (st.1, st.2.1, some b)
      | some a =>
        if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
          else (st.1, st.2.1, none))
        else (if b then (st.1.headD false :: st.1, st.2.1, none)
          else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) →
    ∀ (H : Bool × Bool → ℤ), (∀ r : Bool × Bool, H r = if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1) →
    ∀ (p : List (Bool × Bool)) (s w : List Bool),
      (∀ j, j ≤ p.length → 1 ≤ (s.length : ℤ) + ((p.map H).take j).sum) →
      (((p.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F (s, w, none)).1.length : ℤ) =
        (s.length : ℤ) + (p.map H).sum := by
  intro F hF H hH p
  subst hF
  induction p with
  | nil => intro s w _; simp
  | cons r rest ih =>
    intro s w hyp
    have hyp' : ∀ j, j ≤ rest.length → 1 ≤ (s.length : ℤ) + H r + ((rest.map H).take j).sum := by
      intro j hj
      have h := hyp (j + 1) (by simp; omega)
      simpa [List.map_cons, List.take_succ_cons, List.sum_cons, add_assoc] using h
    obtain ⟨a, c⟩ := r
    have h1 := hyp 1 (by simp)
    simp only [List.map_cons, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil,
      add_zero] at h1
    cases a <;> cases c <;> simp only [List.flatMap_cons, List.cons_append, List.nil_append,
      List.foldl_cons, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons] at hyp' h1 ⊢
    · have hv : H (false, false) = 1 := by rw [hH]; simp
      simp only [hv] at hyp' h1 ⊢
      have ih' := ih (w.headD false :: s) (w.drop 1) (fun j hj => by
        have := hyp' j hj
        simp only [List.length_cons]
        push_cast
        linarith)
      rw [ih']
      simp only [List.length_cons]
      push_cast
      ring
    · have hv : H (false, true) = 1 := by rw [hH]; simp
      simp only [hv] at hyp' h1 ⊢
      have ih' := ih (s.headD false :: s) w (fun j hj => by
        have := hyp' j hj
        simp only [List.length_cons]
        push_cast
        linarith)
      rw [ih']
      simp only [List.length_cons]
      push_cast
      ring
    · have hv : H (true, false) = 0 := by rw [hH]; simp
      simp only [hv] at hyp' h1 ⊢
      have ih' := ih s w (fun j hj => by
        have := hyp' j hj
        linarith)
      rw [ih']
      ring
    · have hv : H (true, true) = -1 := by rw [hH]; simp
      simp only [hv] at hyp' h1 ⊢
      have ih' := ih ((!(s.headD false && (List.drop 1 s).headD false)) :: List.drop 2 s) w
        (fun j hj => by
          have := hyp' j hj
          simp only [List.length_cons, List.length_drop]
          omega)
      rw [ih']
      simp only [List.length_cons, List.length_drop]
      omega

theorem main :
    ∀ (F : List Bool × List Bool × Option Bool → Bool → List Bool × List Bool × Option Bool),
    F = (fun st b => match st.2.2 with
      | none => (st.1, st.2.1, some b)
      | some a =>
        if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
          else (st.1, st.2.1, none))
        else (if b then (st.1.headD false :: st.1, st.2.1, none)
          else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) →
    ∀ (H : Bool × Bool → ℤ), (∀ r : Bool × Bool, H r = if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1) →
    ∀ (A B : List (Bool × Bool)) (x : Bool) (Q : List Bool → Prop),
      (∀ j, j ≤ A.length → 0 ≤ ((A.map H).take j).sum) → (A.map H).sum = 0 →
      ((∃ W : List Bool, W.length ≤ A.countP (fun q : Bool × Bool => !q.1 && !q.2) + B.countP (fun q : Bool × Bool => !q.1 && !q.2) ∧
          Q (((A ++ B).flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F ([x], W, none)).1) ↔
        ∃ g : Bool, ∃ wA wB : List Bool, wA.length = A.countP (fun q : Bool × Bool => !q.1 && !q.2) ∧
          wB.length ≤ B.countP (fun q : Bool × Bool => !q.1 && !q.2) ∧
          ((A.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F ([x], wA, none)).1 = [g] ∧
          Q ((B.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F ([g], wB, none)).1) := by
  intro F hF H hH A B x Q hpre hsum
  have hcond : ∀ j, j ≤ A.length → 1 ≤ (([x] : List Bool).length : ℤ) + ((A.map H).take j).sum := by
    intro j hj
    have := hpre j hj
    simp only [List.length_singleton]
    push_cast
    linarith
  rw [split F hF A B [x] Q]
  constructor
  · rintro ⟨wA, wB, hA, hB, hQ⟩
    have hl := stack_len F hF H hH A [x] wA hcond
    rw [hsum] at hl
    have hl' : (((A.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F ([x], wA, none)).1).length = 1 := by
      simp only [List.length_singleton] at hl
      omega
    obtain ⟨g, hg⟩ := List.length_eq_one_iff.mp hl'
    refine ⟨g, wA, wB, hA, hB, hg, ?_⟩
    rw [hg] at hQ
    exact hQ
  · rintro ⟨g, wA, wB, hA, hB, hg, hQ⟩
    refine ⟨wA, wB, hA, hB, ?_⟩
    rw [hg]
    exact hQ

end MPP.Solutions.Pnp370

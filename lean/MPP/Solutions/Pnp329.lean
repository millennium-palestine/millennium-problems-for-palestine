import Mathlib

namespace MPP.Solutions.Pnp329

theorem main : ∀ (F : List Bool × List Bool × Option Bool → Bool → List Bool × List Bool × Option Bool),
    F = (fun st b => match st.2.2 with
      | none => (st.1, st.2.1, some b)
      | some a =>
        if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
          else (st.1, st.2.1, none))
        else (if b then (st.1.headD false :: st.1, st.2.1, none)
          else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) →
    ∀ (items : List (List (Bool × Bool))) (T : List (Bool × Bool)),
      (∀ b ∈ items, (b.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).sum = 0 ∧
        ∀ j, j ≤ b.length → 0 ≤ ((b.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).take j).sum) →
    ∀ (w : List Bool),
      ((((items.map fun b => b ++ [(true, true)]).flatten ++ T).flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F
          ([false], w, none)).1.headD false =
        (((T.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F
          ((if items.isEmpty then [false] else [true]), w.drop (items.flatten.countP fun q : Bool × Bool => !q.1 && !q.2), none)).1.headD false)
  := by
  intro F hF items T hitems w
  have blocks : ∀ (items : List (List (Bool × Bool))),
          (∀ b ∈ items, (b.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).sum = 0 ∧
            ∀ j, j ≤ b.length → 0 ≤ ((b.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).take j).sum) →
          ∀ (x : Bool) (w : List Bool),
            ((items.map fun b => b ++ [(true, true)]).flatten.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F ([x], w, none) =
              ((if items.isEmpty then [x] else [true]), w.drop (items.flatten.countP fun q : Bool × Bool => !q.1 && !q.2), none) := by
    intro items
    have nand : ∀ (b : List (Bool × Bool)) (x : Bool) (w : List Bool),
        (b.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).sum = 0 →
        (∀ j, j ≤ b.length → 0 ≤ ((b.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).take j).sum) →
        ((b ++ [(true, true)]).flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F ([x], w, none) =
          ([true], w.drop (b.countP fun q : Bool × Bool => !q.1 && !q.2), none) := by
      intro b x w hsum hnn
      set H : Bool × Bool → ℤ := (fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1) with hH
      have pairStep : ∀ (s w : List Bool) (r : Bool × Bool), (r = (true, true) → 2 ≤ s.length) →
          ∃ s1 w1, ([r.1, r.2] : List Bool).foldl F (s, w, none) = (s1, w1, none) ∧
            (s1.length : ℤ) = s.length + H r ∧
            w1 = w.drop ([r].countP fun q : Bool × Bool => !q.1 && !q.2) := by
        intro s w r hr
        obtain ⟨a, c⟩ := r
        rw [hF]
        cases a <;> cases c
        · exact ⟨w.headD false :: s, w.drop 1, rfl, by simp [hH], by simp⟩
        · exact ⟨s.headD false :: s, w, rfl, by simp [hH], by simp⟩
        · exact ⟨s, w, rfl, by simp [hH], by simp⟩
        · have h2 := hr rfl
          refine ⟨(!(s.headD false && (s.drop 1).headD false)) :: s.drop 2, w, rfl, ?_, by simp⟩
          simp [hH, List.length_drop]
          omega
      have block : ∀ (p : List (Bool × Bool)) (s w : List Bool),
          (∀ j, j ≤ p.length → (1 : ℤ) ≤ s.length + ((p.map H).take j).sum) →
          ∃ s' w', (p.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F (s, w, none) = (s', w', none) ∧
            (s'.length : ℤ) = s.length + (p.map H).sum ∧
            w' = w.drop (p.countP fun q : Bool × Bool => !q.1 && !q.2) := by
        intro p
        induction p with
        | nil => intro s w _; exact ⟨s, w, by simp, by simp, by simp⟩
        | cons r p ih =>
          intro s w hpre
          have hr : r = (true, true) → 2 ≤ s.length := by
            intro hr'
            have h1 := hpre 1 (by simp)
            rw [hr'] at h1
            simp [hH] at h1
            omega
          obtain ⟨s1, w1, h1, hl1, hw1⟩ := pairStep s w r hr
          obtain ⟨s', w', h2, hl2, hw2⟩ := ih s1 w1 (by
            intro j hj
            have h3 := hpre (j + 1) (by simp; omega)
            simp only [List.map_cons, List.take_succ_cons, List.sum_cons] at h3
            rw [hl1]
            linarith)
          refine ⟨s', w', ?_, ?_, ?_⟩
          · simp only [List.flatMap_cons, List.foldl_append]
            rw [h1]
            exact h2
          · simp only [List.map_cons, List.sum_cons]
            rw [hl2, hl1]
            ring
          · rw [hw2, hw1, List.drop_drop]
            congr 1
            simp [List.countP_cons]
            omega
      have hb := block b [x] w (by
        intro j hj
        have h3 := hnn j hj
        simp
        linarith)
      obtain ⟨s', w', h2, hl2, hw2⟩ := hb
      have hl : s'.length = 1 := by
        have h4 : (s'.length : ℤ) = 1 := by
          rw [hl2, hsum]
          simp
        omega
      obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hl
      rw [List.flatMap_append, List.foldl_append, h2, hw2]
      rw [hF]
      cases y <;> rfl
    induction items with
    | nil => intro _ x w; simp
    | cons b items ih =>
      intro hitems x w
      have hb := hitems b (by simp)
      have hrest := ih (fun b' hb' => hitems b' (by simp [hb']))
      have e : ((b :: items).map fun b => b ++ [(true, true)]).flatten =
          (b ++ [(true, true)]) ++ (items.map fun b => b ++ [(true, true)]).flatten := by simp
      rw [e, List.flatMap_append, List.foldl_append, nand b x w hb.1 hb.2,
        hrest true (w.drop (b.countP fun q : Bool × Bool => !q.1 && !q.2))]
      simp [List.drop_drop, List.countP_append, List.flatten_cons, Nat.add_comm]
  rw [List.flatMap_append, List.foldl_append, blocks items hitems false w]

end MPP.Solutions.Pnp329

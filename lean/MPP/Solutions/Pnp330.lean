import Mathlib

namespace MPP.Solutions.Pnp330

theorem main : ∀ (F : List Bool × List Bool × Option Bool → Bool → List Bool × List Bool × Option Bool),
    F = (fun st b => match st.2.2 with
      | none => (st.1, st.2.1, some b)
      | some a =>
        if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
          else (st.1, st.2.1, none))
        else (if b then (st.1.headD false :: st.1, st.2.1, none)
          else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) →
    ∀ q : List (Bool × Bool), ∃ (items : List (List (Bool × Bool))) (T : List (Bool × Bool)),
      q = (items.map fun b => b ++ [(true, true)]).flatten ++ T ∧
      (∀ b ∈ items, (b.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).sum = 0 ∧
        ∀ j, j ≤ b.length → 0 ≤ ((b.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).take j).sum) ∧
      (∀ j, j ≤ T.length → 0 ≤ ((T.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).take j).sum) ∧
      ∀ w : List Bool,
        (((q.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F ([false], w, none)).1.headD false) =
          (((T.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F
            ((if items.isEmpty then [false] else [true]), w.drop (items.flatten.countP fun q : Bool × Bool => !q.1 && !q.2), none)).1.headD false)
  := by
  intro F hF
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
  set H : Bool × Bool → ℤ := (fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1) with hH
  have hval : ∀ r : Bool × Bool, H r = -1 ∨ H r = 0 ∨ H r = 1 := by
    intro r
    simp only [hH]
    split_ifs <;> simp
  have hHm1 : ∀ r : Bool × Bool, H r = -1 → r = (true, true) := by
    intro r hr
    obtain ⟨a, b⟩ := r
    cases a <;> cases b <;> first | rfl | (simp only [hH] at hr; norm_num at hr)
  have decomp : ∀ q : List (Bool × Bool), ¬ (∀ j, j ≤ q.length → 0 ≤ ((q.map H).take j).sum) →
      ∃ p rest : List (Bool × Bool), q = p ++ (true, true) :: rest ∧ (p.map H).sum = 0 ∧
        ∀ j, j ≤ p.length → 0 ≤ ((p.map H).take j).sum := by
    intro q hnn
    classical
    have hex : ∃ j, j ≤ q.length ∧ ((q.map H).take j).sum < 0 := by
      push_neg at hnn
      exact hnn
    obtain ⟨hjle, hjneg⟩ := Nat.find_spec hex
    have hmin : ∀ m, m < Nat.find hex → 0 ≤ ((q.map H).take m).sum := by
      intro m hm
      have hm' := Nat.find_min hex hm
      push_neg at hm'
      exact hm' (by omega)
    have hf0 : Nat.find hex ≠ 0 := by
      intro h0
      rw [h0] at hjneg
      simp at hjneg
    obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hmlen : m < q.length := by omega
    have hpm0 := hmin m (by omega)
    have hsucc : ((q.map H).take (m + 1)).sum = ((q.map H).take m).sum + H q[m] := by
      rw [List.sum_take_succ (q.map H) m (by simpa using hmlen)]
      simp
    have hjneg' : ((q.map H).take (m + 1)).sum < 0 := by
      rw [← hm]
      exact hjneg
    rw [hsucc] at hjneg'
    have hHq := hval q[m]
    have hHneg : H q[m] = -1 := by omega
    have hqm : q[m] = (true, true) := hHm1 _ hHneg
    have hsum0 : ((q.map H).take m).sum = 0 := by omega
    have hmapt : ∀ k, (q.take k).map H = (q.map H).take k := by
      intro k
      simp [List.map_take]
    have hpm : ∀ k, ((q.take k).map H).sum = ((q.map H).take k).sum := by
      intro k
      rw [hmapt]
    refine ⟨q.take m, q.drop (m + 1), ?_, ?_, ?_⟩
    · conv_lhs => rw [← List.take_append_drop m q]
      rw [List.drop_eq_getElem_cons hmlen, hqm]
    · rw [hpm, hsum0]
    · intro j hj
      have hj2 := hj
      simp only [List.length_take] at hj2
      have hjm : j ≤ m := by omega
      rw [hmapt, List.take_take, min_eq_left hjm]
      exact hmin j (by omega)
  have main : ∀ n : ℕ, ∀ q : List (Bool × Bool), q.length ≤ n →
      ∃ (items : List (List (Bool × Bool))) (T : List (Bool × Bool)),
        q = (items.map fun b => b ++ [(true, true)]).flatten ++ T ∧
        (∀ b ∈ items, (b.map H).sum = 0 ∧ ∀ j, j ≤ b.length → 0 ≤ ((b.map H).take j).sum) ∧
        (∀ j, j ≤ T.length → 0 ≤ ((T.map H).take j).sum) ∧
        ∀ x w, ((q.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F ([x], w, none)).1.headD false =
          ((T.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F
            ((if items.isEmpty then [x] else [true]),
             w.drop (items.flatten.countP fun q : Bool × Bool => !q.1 && !q.2), none)).1.headD false := by
    intro n
    induction n with
    | zero =>
      intro q hlen
      have hq : q = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hq
      exact ⟨[], [], by simp, by simp, by simp, fun x w => by simp⟩
    | succ n ih =>
      intro q hlen
      by_cases hnn : ∀ j, j ≤ q.length → 0 ≤ ((q.map H).take j).sum
      · exact ⟨[], q, by simp, by simp, hnn, fun x w => by simp⟩
      · obtain ⟨p, rest, hsplit, hpsum, hpn⟩ := decomp q hnn
        have hlen' : rest.length ≤ n := by
          have hc := congrArg List.length hsplit
          simp at hc
          omega
        obtain ⟨items', T, hq', hitems', hT', heq'⟩ := ih rest hlen'
        refine ⟨p :: items', T, ?_, ?_, hT', ?_⟩
        · rw [hsplit, hq']
          simp [List.append_assoc]
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact ⟨hpsum, hpn⟩
          · exact hitems' b hb'
        · intro x w
          have hA := nand p x w hpsum hpn
          have e : (p ++ (true, true) :: rest).flatMap (fun r : Bool × Bool => [r.1, r.2]) =
              (p ++ [(true, true)]).flatMap (fun r : Bool × Bool => [r.1, r.2]) ++
                rest.flatMap (fun r : Bool × Bool => [r.1, r.2]) := by
            simp [List.flatMap_append]
          rw [hsplit, e, List.foldl_append, hA, heq' true (w.drop (p.countP fun q : Bool × Bool => !q.1 && !q.2))]
          simp [List.countP_append, List.drop_drop, List.flatten_cons]
  intro q
  obtain ⟨items, T, h1, h2, h3, h4⟩ := main q.length q le_rfl
  exact ⟨items, T, h1, h2, h3, fun w => h4 false w⟩

end MPP.Solutions.Pnp330

import Mathlib

namespace MPP.Solutions.Pnp336

-- pnp-294 (inlined): balanced prefix at the last zero of a nonnegative walk
theorem main294 : ∀ (H : Bool × Bool → ℤ), (∀ r : Bool × Bool, H r = if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1) →
    ∀ q : List (Bool × Bool), (∀ j, j ≤ q.length → 0 ≤ ((q.map H).take j).sum) → 0 < (q.map H).sum →
    ∃ p s : List (Bool × Bool), ∃ r : Bool × Bool, q = p ++ r :: s ∧ H r = 1 ∧ (p.map H).sum = 0 ∧
      (∀ j, j ≤ p.length → 0 ≤ ((p.map H).take j).sum) ∧ (∀ j, j ≤ s.length → 0 ≤ ((s.map H).take j).sum) := by
  intro H hH q hnn hpos
  have hHv : ∀ r : Bool × Bool, H r = -1 ∨ H r = 0 ∨ H r = 1 := by
    intro r
    rw [hH r]
    split_ifs <;> simp
  have hLen : (q.map H).length = q.length := by simp
  -- k is the last index at most n whose prefix sum is zero
  set k := Nat.findGreatest (fun j => ((q.map H).take j).sum = 0) q.length with hk
  have hk1 : ((q.map H).take k).sum = 0 :=
    Nat.findGreatest_spec (P := fun j => ((q.map H).take j).sum = 0) (Nat.zero_le _) (by simp)
  have hkn : k ≤ q.length := Nat.findGreatest_le _
  have hmax : ∀ i, k < i → i ≤ q.length → ((q.map H).take i).sum ≠ 0 := by
    intro i hi hin h
    exact Nat.findGreatest_is_greatest hi hin h
  have hklt : k < q.length := by
    rcases Nat.lt_or_ge k q.length with h | h
    · exact h
    · exfalso
      have hk' : k = q.length := le_antisymm hkn h
      rw [hk', ← hLen, List.take_length] at hk1
      omega
  have hq : q = q.take k ++ q[k] :: q.drop (k + 1) := by
    conv_lhs => rw [← List.take_append_drop k q]
    rw [List.drop_eq_getElem_cons hklt]
  -- the prefix sum after the step at k is the value of that step
  have h1 : ((q.map H).take (k + 1)).sum = H q[k] := by
    rw [List.sum_take_succ (q.map H) k (by rw [hLen]; exact hklt), hk1]
    simp
  -- the step at k is an up step
  have hHr : H q[k] = 1 := by
    have h2 := hnn (k + 1) (by omega)
    have h3 := hmax (k + 1) (by omega) (by omega)
    rw [h1] at h2 h3
    rcases hHv q[k] with h | h | h <;> rw [h] at h2 h3 ⊢ <;> omega
  refine ⟨q.take k, q.drop (k + 1), q[k], hq, hHr, ?_, ?_, ?_⟩
  · rw [List.map_take]
    exact hk1
  · intro j hj
    have hpl : (q.take k).length = k := by
      rw [List.length_take]
      omega
    rw [hpl] at hj
    rw [List.map_take, List.take_take, Nat.min_eq_left hj]
    exact hnn j (by omega)
  · intro j hj
    have hsl : (q.drop (k + 1)).length = q.length - (k + 1) := by simp
    rw [hsl] at hj
    have hdrop : (q.drop (k + 1)).map H = (q.map H).drop (k + 1) := by simp
    have hsplit : ((q.map H).take (k + 1 + j)).sum
        = ((q.map H).take (k + 1)).sum + (((q.map H).drop (k + 1)).take j).sum := by
      rw [List.take_add, List.sum_append]
    have hnn' := hnn (k + 1 + j) (by omega)
    have hne := hmax (k + 1 + j) (by omega) (by omega)
    have hpos' : 0 < ((q.map H).take (k + 1 + j)).sum := lt_of_le_of_ne hnn' (Ne.symm hne)
    rw [hdrop]
    rw [hsplit, h1, hHr] at hpos'
    linarith

-- pnp-332 (inlined): one step of the nonnegative tail from the up-step value
theorem pair_step
    (F : List Bool × List Bool × Option Bool → Bool → List Bool × List Bool × Option Bool)
    (hF : F = fun st b => match st.2.2 with
      | none => (st.1, st.2.1, some b)
      | some a =>
        if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
          else (st.1, st.2.1, none))
        else (if b then (st.1.headD false :: st.1, st.2.1, none)
          else (st.2.1.headD false :: st.1, st.2.1.drop 1, none)))
    (H : Bool × Bool → ℤ)
    (hH : ∀ r : Bool × Bool, H r = if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1)
    (r : Bool × Bool) (s w : List Bool) (hs : r.1 && r.2 = true → 2 ≤ s.length) :
    ∃ s1 : List Bool, [r.1, r.2].foldl F (s, w, none) =
        (s1, w.drop ([r].countP fun q : Bool × Bool => !q.1 && !q.2), none) ∧
      (s1.length : ℤ) = s.length + H r := by
  obtain ⟨a, c⟩ := r
  rw [hH]
  subst hF
  cases a <;> cases c
  · exact ⟨w.headD false :: s, by simp, by simp⟩
  · exact ⟨s.headD false :: s, by simp, by simp⟩
  · exact ⟨s, by simp, by simp⟩
  · have h2 : 2 ≤ s.length := hs rfl
    refine ⟨(!(s.headD false && (s.drop 1).headD false)) :: s.drop 2, by simp, ?_⟩
    simp only [List.length_cons, List.length_drop]
    simp
    omega

theorem core
    (F : List Bool × List Bool × Option Bool → Bool → List Bool × List Bool × Option Bool)
    (hF : F = fun st b => match st.2.2 with
      | none => (st.1, st.2.1, some b)
      | some a =>
        if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
          else (st.1, st.2.1, none))
        else (if b then (st.1.headD false :: st.1, st.2.1, none)
          else (st.2.1.headD false :: st.1, st.2.1.drop 1, none)))
    (H : Bool × Bool → ℤ)
    (hH : ∀ r : Bool × Bool, H r = if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1) :
    ∀ (p : List (Bool × Bool)) (s w : List Bool),
      (∀ j, j ≤ p.length → 1 ≤ (s.length : ℤ) + ((p.map H).take j).sum) →
      ∃ s' : List Bool,
        (p.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F (s, w, none) =
          (s', w.drop (p.countP fun q : Bool × Bool => !q.1 && !q.2), none) ∧
        (s'.length : ℤ) = s.length + (p.map H).sum := by
  intro p
  induction p with
  | nil =>
    intro s w _
    exact ⟨s, by simp, by simp⟩
  | cons r rest ih =>
    intro s w hp
    have h1 := hp 1 (by simp)
    have e1 : ((r :: rest).map H).take 1 = [H r] := rfl
    rw [e1, List.sum_cons, List.sum_nil, add_zero] at h1
    have hs : r.1 && r.2 = true → 2 ≤ s.length := by
      intro hr
      have hr1 : r.1 = true := (Bool.and_eq_true _ _).mp hr |>.1
      have hr2 : r.2 = true := by
        have := (Bool.and_eq_true _ _).mp hr |>.2
        simpa using this
      have hH' : H r = -1 := by
        rw [hH, hr1, hr2]
        simp
      rw [hH'] at h1
      omega
    obtain ⟨s1, h2, hl1⟩ := pair_step F hF H hH r s w hs
    have hp' : ∀ j, j ≤ rest.length → 1 ≤ (s1.length : ℤ) + ((rest.map H).take j).sum := by
      intro j hj
      have h3 := hp (j + 1) (by simp; omega)
      have e2 : ((r :: rest).map H).take (j + 1) = H r :: (rest.map H).take j := rfl
      rw [e2, List.sum_cons] at h3
      rw [hl1]
      omega
    obtain ⟨s', h3, hl3⟩ := ih s1 (w.drop ([r].countP fun q : Bool × Bool => !q.1 && !q.2)) hp'
    refine ⟨s', ?_, ?_⟩
    · rw [List.flatMap_cons, List.foldl_append, h2, h3]
      have hc : (r :: rest).countP (fun q : Bool × Bool => !q.1 && !q.2) =
          [r].countP (fun q : Bool × Bool => !q.1 && !q.2) + rest.countP (fun q : Bool × Bool => !q.1 && !q.2) := by
        simp [List.countP_cons]
        omega
      rw [hc, List.drop_drop]
    · rw [hl3, hl1]
      simp only [List.map_cons, List.sum_cons]
      ring

theorem pair_step_tail
    (F : List Bool × List Bool × Option Bool → Bool → List Bool × List Bool × Option Bool)
    (hF : F = fun st b => match st.2.2 with
      | none => (st.1, st.2.1, some b)
      | some a =>
        if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
          else (st.1, st.2.1, none))
        else (if b then (st.1.headD false :: st.1, st.2.1, none)
          else (st.2.1.headD false :: st.1, st.2.1.drop 1, none)))
    (H : Bool × Bool → ℤ)
    (hH : ∀ r : Bool × Bool, H r = if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1)
    (r : Bool × Bool) (s t w : List Bool) (hs : 1 ≤ s.length) (hnand : r.1 && r.2 = true → 2 ≤ s.length) :
    ∃ s1 : List Bool,
      [r.1, r.2].foldl F (s, w, none) = (s1, w.drop ([r].countP fun q : Bool × Bool => !q.1 && !q.2), none) ∧
      (s1.length : ℤ) = s.length + H r ∧
      [r.1, r.2].foldl F (s ++ t, w, none) = (s1 ++ t, w.drop ([r].countP fun q : Bool × Bool => !q.1 && !q.2), none) := by
  obtain ⟨a, c⟩ := r
  subst hF
  rw [hH]
  rcases s with _ | ⟨x, s0⟩
  · simp at hs
  cases a <;> cases c
  · exact ⟨w.headD false :: x :: s0, by simp, by simp, by simp⟩
  · exact ⟨x :: x :: s0, by simp, by simp, by simp⟩
  · exact ⟨x :: s0, by simp, by simp, by simp⟩
  · rcases s0 with _ | ⟨y, s2⟩
    · simp at hnand
    · refine ⟨(!(x && y)) :: s2, by simp, by simp, by simp⟩

theorem core_tail
    (F : List Bool × List Bool × Option Bool → Bool → List Bool × List Bool × Option Bool)
    (hF : F = fun st b => match st.2.2 with
      | none => (st.1, st.2.1, some b)
      | some a =>
        if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
          else (st.1, st.2.1, none))
        else (if b then (st.1.headD false :: st.1, st.2.1, none)
          else (st.2.1.headD false :: st.1, st.2.1.drop 1, none)))
    (H : Bool × Bool → ℤ)
    (hH : ∀ r : Bool × Bool, H r = if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1) :
    ∀ (p : List (Bool × Bool)) (s t w : List Bool),
      (∀ j, j ≤ p.length → 1 ≤ (s.length : ℤ) + ((p.map H).take j).sum) →
      ∃ s' : List Bool,
        (p.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F (s, w, none) =
          (s', w.drop (p.countP fun q : Bool × Bool => !q.1 && !q.2), none) ∧
        (s'.length : ℤ) = s.length + (p.map H).sum ∧
        (p.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F (s ++ t, w, none) =
          (s' ++ t, w.drop (p.countP fun q : Bool × Bool => !q.1 && !q.2), none) := by
  intro p
  induction p with
  | nil =>
    intro s t w _
    exact ⟨s, by simp, by simp, by simp⟩
  | cons r rest ih =>
    intro s t w hp
    have h0 := hp 0 (by simp)
    have hs : 1 ≤ s.length := by simpa using h0
    have h1 := hp 1 (by simp)
    have e1 : ((r :: rest).map H).take 1 = [H r] := rfl
    rw [e1, List.sum_cons, List.sum_nil, add_zero] at h1
    have hnand : r.1 && r.2 = true → 2 ≤ s.length := by
      intro hr
      have hr1 : r.1 = true := (Bool.and_eq_true _ _).mp hr |>.1
      have hr2 : r.2 = true := by
        have := (Bool.and_eq_true _ _).mp hr |>.2
        simpa using this
      have hH' : H r = -1 := by
        rw [hH, hr1, hr2]
        simp
      rw [hH'] at h1
      omega
    obtain ⟨s1, h2, hl1, h2t⟩ := pair_step_tail F hF H hH r s t w hs hnand
    have hp' : ∀ j, j ≤ rest.length → 1 ≤ (s1.length : ℤ) + ((rest.map H).take j).sum := by
      intro j hj
      have h3 := hp (j + 1) (by simp; omega)
      have e2 : ((r :: rest).map H).take (j + 1) = H r :: (rest.map H).take j := rfl
      rw [e2, List.sum_cons] at h3
      rw [hl1]
      omega
    obtain ⟨s', h3, hl3, h3t⟩ := ih s1 t (w.drop ([r].countP fun q : Bool × Bool => !q.1 && !q.2)) hp'
    have hc : (r :: rest).countP (fun q : Bool × Bool => !q.1 && !q.2) =
        [r].countP (fun q : Bool × Bool => !q.1 && !q.2) + rest.countP (fun q : Bool × Bool => !q.1 && !q.2) := by
      simp [List.countP_cons]
      omega
    refine ⟨s', ?_, ?_, ?_⟩
    · rw [List.flatMap_cons, List.foldl_append, h2, h3, hc, List.drop_drop]
    · rw [hl3, hl1]
      simp only [List.map_cons, List.sum_cons]
      ring
    · rw [List.flatMap_cons, List.foldl_append, h2t, h3t, hc, List.drop_drop]

theorem tail_top : ∀ (F : List Bool × List Bool × Option Bool → Bool → List Bool × List Bool × Option Bool),
    F = (fun st b => match st.2.2 with
      | none => (st.1, st.2.1, some b)
      | some a =>
        if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
          else (st.1, st.2.1, none))
        else (if b then (st.1.headD false :: st.1, st.2.1, none)
          else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) →
    ∀ (T : List (Bool × Bool)),
      (∀ j, j ≤ T.length → 0 ≤ ((T.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).take j).sum) →
    ∀ (u : Bool) (t w : List Bool),
      ((T.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F (u :: t, w, none)).1.headD false =
        ((T.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F ([u], w, none)).1.headD false := by
  intro F hF T hnn u t w
  obtain ⟨s', h, hl, h't⟩ := core_tail F hF (fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1)
    (fun r => rfl) T [u] t w (by
      intro j hj
      have h0 := hnn j hj
      beta_reduce at h0 ⊢
      simp only [List.length_singleton]
      push_cast
      linarith)
  have hne : s' ≠ [] := by
    intro he
    have hsum : 0 ≤ (T.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).sum := by
      have h0 := hnn T.length le_rfl
      rwa [List.take_of_length_le (by simp)] at h0
    rw [he] at hl
    simp only [List.length_nil, List.length_singleton] at hl
    push_cast at hl
    omega
  obtain ⟨y, s'', rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [List.singleton_append] at h't
  rw [h't, h]
  simp


theorem main332 : ∀ (F : List Bool × List Bool × Option Bool → Bool → List Bool × List Bool × Option Bool),
    F = (fun st b => match st.2.2 with
      | none => (st.1, st.2.1, some b)
      | some a =>
        if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
          else (st.1, st.2.1, none))
        else (if b then (st.1.headD false :: st.1, st.2.1, none)
          else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) →
    ∀ (B : List (Bool × Bool)) (c : Bool) (R : List (Bool × Bool)),
      (B.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).sum = 0 →
      (∀ j, j ≤ B.length → 0 ≤ ((B.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).take j).sum) →
      (∀ j, j ≤ R.length → 0 ≤ ((R.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).take j).sum) →
      ∀ (g : Bool) (w : List Bool),
        (((B ++ (false, c) :: R).flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F ([g], w, none)).1.headD false =
          ((R.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F
            ([if c then ((B.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F ([g], w, none)).1.headD false
              else (w.drop (B.countP fun q : Bool × Bool => !q.1 && !q.2)).headD false],
             (w.drop (B.countP fun q : Bool × Bool => !q.1 && !q.2)).drop (if c then 0 else 1), none)).1.headD false := by
  intro F hF B c R hsum hnn hR g w
  have hblock := core F hF (fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1)
    (fun r => rfl) B [g] w (by
      intro j hj
      have h0 := hnn j hj
      beta_reduce at h0 ⊢
      simp only [List.length_singleton]
      push_cast
      linarith)
  obtain ⟨s', hB, hl⟩ := hblock
  have hl1 : s'.length = 1 := by
    simp only [List.length_singleton] at hl
    rw [hsum] at hl
    omega
  obtain ⟨y, rfl⟩ : ∃ y, s' = [y] := by
    rcases s' with _ | ⟨y, _ | ⟨z, t⟩⟩
    · simp at hl1
    · exact ⟨y, rfl⟩
    · simp at hl1
  rw [List.flatMap_append, List.foldl_append, hB]
  have hf : ((false, c) :: R).flatMap (fun r : Bool × Bool => [r.1, r.2]) =
      [false, c] ++ R.flatMap (fun r : Bool × Bool => [r.1, r.2]) := by
    simp
  rw [hf, List.foldl_append]
  cases c
  · have hstep : [false, false].foldl F ([y], w.drop (B.countP fun q : Bool × Bool => !q.1 && !q.2), none) =
        ((w.drop (B.countP fun q : Bool × Bool => !q.1 && !q.2)).headD false :: [y],
          (w.drop (B.countP fun q : Bool × Bool => !q.1 && !q.2)).drop 1, none) := by
      subst hF
      simp
    rw [hstep]
    have key := tail_top F hF R hR ((w.drop (B.countP fun q : Bool × Bool => !q.1 && !q.2)).headD false) [y]
      ((w.drop (B.countP fun q : Bool × Bool => !q.1 && !q.2)).drop 1)
    simpa using key
  · have hstep : [false, true].foldl F ([y], w.drop (B.countP fun q : Bool × Bool => !q.1 && !q.2), none) =
        (y :: [y], w.drop (B.countP fun q : Bool × Bool => !q.1 && !q.2), none) := by
      subst hF
      simp
    rw [hstep]
    have key := tail_top F hF R hR y [y] (w.drop (B.countP fun q : Bool × Bool => !q.1 && !q.2))
    simpa using key

theorem main : ∀ (F : List Bool × List Bool × Option Bool → Bool → List Bool × List Bool × Option Bool),
    F = (fun st b => match st.2.2 with
      | none => (st.1, st.2.1, some b)
      | some a =>
        if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
          else (st.1, st.2.1, none))
        else (if b then (st.1.headD false :: st.1, st.2.1, none)
          else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) →
    ∀ (q : List (Bool × Bool)),
      (∀ j, j ≤ q.length → 0 ≤ ((q.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).take j).sum) →
      0 < (q.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).sum →
      ∀ (g : Bool) (w : List Bool),
        ∃ (p s : List (Bool × Bool)) (c : Bool),
          q = p ++ (false, c) :: s ∧
          (p.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).sum = 0 ∧
          (∀ j, j ≤ p.length → 0 ≤ ((p.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).take j).sum) ∧
          (∀ j, j ≤ s.length → 0 ≤ ((s.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).take j).sum) ∧
          (((q.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F ([g], w, none)).1.headD false =
            ((s.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F
              ([if c then ((p.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F ([g], w, none)).1.headD false
                else (w.drop (p.countP fun q : Bool × Bool => !q.1 && !q.2)).headD false],
               (w.drop (p.countP fun q : Bool × Bool => !q.1 && !q.2)).drop (if c then 0 else 1), none)).1.headD false) := by
  intro F hF q hnn hpos g w
  obtain ⟨p, s, r, hq, hr, hp0, hpn, hsn⟩ :=
    main294 (fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1)
      (fun r => rfl) q hnn hpos
  obtain ⟨a, c⟩ := r
  have ha : a = false := by
    simp only at hr
    cases a <;> cases c <;> simp_all
  subst ha
  subst hq
  refine ⟨p, s, c, rfl, hp0, hpn, hsn, ?_⟩
  exact main332 F hF p c s hp0 hpn hsn g w

end MPP.Solutions.Pnp336

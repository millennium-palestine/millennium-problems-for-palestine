import Mathlib
import MPP.Solutions.Pnp212
import MPP.Solutions.Pnp331
import MPP.Solutions.Pnp335
import MPP.Solutions.Pnp336

namespace MPP.Solutions.Pnp399

theorem main : ∀ (W : List Bool) (P q : List (Bool × Bool)),
  (∀ j, j ≤ q.length → 0 ≤ ((q.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).take j).sum) →
  0 < (q.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).sum →
  ∀ (g : Bool) (t w : List Bool),
    (P.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl MPP.Solutions.Pnp212.step212 ([], W, none) = (g :: t, w, none) →
    ∃ (p s : List (Bool × Bool)) (c : Bool),
      q = p ++ (false, c) :: s ∧
      (p.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).sum = 0 ∧
      (∀ j, j ≤ p.length → 0 ≤ ((p.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).take j).sum) ∧
      (∀ j, j ≤ s.length → 0 ≤ ((s.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).take j).sum) ∧
      ((P ++ p ++ [(false, c)]).flatMap fun r : Bool × Bool => [r.1, r.2]).foldl MPP.Solutions.Pnp212.step212 ([], W, none) =
        (if c then (((p.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl MPP.Solutions.Pnp212.step212 ([g], w, none)).1.headD false ::
              ((p.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl MPP.Solutions.Pnp212.step212 ([g], w, none)).1.headD false :: t,
              w.drop (p.countP fun q : Bool × Bool => !q.1 && !q.2), none)
         else ((w.drop (p.countP fun q : Bool × Bool => !q.1 && !q.2)).headD false ::
              ((p.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl MPP.Solutions.Pnp212.step212 ([g], w, none)).1.headD false :: t,
              (w.drop (p.countP fun q : Bool × Bool => !q.1 && !q.2)).drop 1, none))
  := by
  intro W P q hnn hpos g t w hP
  obtain ⟨F, hF⟩ : ∃ F, F = MPP.Solutions.Pnp212.step212 := ⟨_, rfl⟩
  rw [← hF] at hP ⊢
  set H : Bool × Bool → ℤ := (fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1) with hH
  have pairStep : ∀ (s w : List Bool) (r : Bool × Bool), 1 ≤ s.length → (r = (true, true) → 2 ≤ s.length) →
      ∃ s1 w1, (∀ t : List Bool, ([r.1, r.2] : List Bool).foldl F (s ++ t, w, none) = (s1 ++ t, w1, none)) ∧
        (s1.length : ℤ) = s.length + H r ∧
        w1 = w.drop ([r].countP fun q : Bool × Bool => !q.1 && !q.2) := by
    intro s w r hs hr
    obtain ⟨a, c'⟩ := r
    rw [hF]
    cases a <;> cases c'
    · refine ⟨w.headD false :: s, w.drop 1, fun t => rfl, by simp [hH], by simp⟩
    · refine ⟨s.headD false :: s, w, fun t => ?_, by simp [hH], by simp⟩
      rcases s with _ | ⟨x, s⟩
      · simp at hs
      · rfl
    · exact ⟨s, w, fun t => rfl, by simp [hH], by simp⟩
    · have h2 := hr rfl
      refine ⟨(!(s.headD false && (s.drop 1).headD false)) :: s.drop 2, w, fun t => ?_, ?_, by simp⟩
      · rcases s with _ | ⟨x, _ | ⟨y, s⟩⟩
        · simp at hs
        · simp at h2
        · rfl
      · simp [hH, List.length_drop]
        omega
  have block : ∀ (q : List (Bool × Bool)) (s w : List Bool),
      (∀ j, j ≤ q.length → (1 : ℤ) ≤ s.length + ((q.map H).take j).sum) →
      ∃ s' w', (∀ t : List Bool, (q.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F (s ++ t, w, none) = (s' ++ t, w', none)) ∧
        (s'.length : ℤ) = s.length + (q.map H).sum ∧
        w' = w.drop (q.countP fun q' : Bool × Bool => !q'.1 && !q'.2) := by
    intro q
    induction q with
    | nil => intro s w _; exact ⟨s, w, fun t => by simp, by simp, by simp⟩
    | cons r q ih =>
      intro s w hpre
      have hs : 1 ≤ s.length := by
        have h0 := hpre 0 (by simp)
        simp at h0
        omega
      have hr : r = (true, true) → 2 ≤ s.length := by
        intro hr'
        have h1 := hpre 1 (by simp)
        rw [hr'] at h1
        simp [hH] at h1
        omega
      obtain ⟨s1, w1, h1, hl1, hw1⟩ := pairStep s w r hs hr
      obtain ⟨s', w', h2, hl2, hw2⟩ := ih s1 w1 (by
        intro j hj
        have h3 := hpre (j + 1) (by simp; omega)
        simp only [List.map_cons, List.take_succ_cons, List.sum_cons] at h3
        rw [hl1]
        linarith)
      refine ⟨s', w', fun t => ?_, ?_, ?_⟩
      · simp only [List.flatMap_cons, List.foldl_append]
        rw [h1 t]
        exact h2 t
      · simp only [List.map_cons, List.sum_cons]
        rw [hl2, hl1]
        ring
      · rw [hw2, hw1, List.drop_drop]
        congr 1
        simp [List.countP_cons]
        omega
  have hH' : ∀ r : Bool × Bool, H r = if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1 := fun r => rfl
  have split : ∀ (H' : Bool × Bool → ℤ), (∀ r : Bool × Bool, H' r = if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1) →
      ∀ q : List (Bool × Bool), (∀ j, j ≤ q.length → 0 ≤ ((q.map H').take j).sum) → 0 < (q.map H').sum →
      ∃ p s : List (Bool × Bool), ∃ r : Bool × Bool, q = p ++ r :: s ∧ H' r = 1 ∧ (p.map H').sum = 0 ∧
        (∀ j, j ≤ p.length → 0 ≤ ((p.map H').take j).sum) ∧ (∀ j, j ≤ s.length → 0 ≤ ((s.map H').take j).sum) := by
    intro H' hH' q hnn hpos
    have hval : ∀ r, H' r = -1 ∨ H' r = 0 ∨ H' r = 1 := by
      intro r
      rw [hH' r]
      split_ifs <;> simp
    obtain ⟨k, hk⟩ : ∃ k, k = Nat.findGreatest (fun i => ((q.map H').take i).sum = 0) q.length := ⟨_, rfl⟩
    have h0 : ((q.map H').take 0).sum = 0 := by simp
    have hPk : ((q.map H').take k).sum = 0 := by
      rw [hk]
      exact Nat.findGreatest_spec (P := fun i => ((q.map H').take i).sum = 0) (Nat.zero_le _) h0
    have hmax : ∀ i, k < i → i ≤ q.length → ((q.map H').take i).sum ≠ 0 := by
      intro i hi hin
      rw [hk] at hi
      exact Nat.findGreatest_is_greatest hi hin
    have take_split : ∀ (L : List ℤ) (a b : ℕ), (L.take (a + b)).sum = (L.take a).sum + ((L.drop a).take b).sum := by
      intro L a b
      rw [List.take_add, List.sum_append]
    have hkle : k ≤ q.length := by
      rw [hk]
      exact Nat.findGreatest_le _
    have hkn : k < q.length := by
      rcases Nat.lt_or_ge k q.length with h | h
      · exact h
      · exfalso
        have hEq : k = q.length := le_antisymm hkle h
        have hfull : (q.map H').take q.length = q.map H' := by simp
        rw [hEq, hfull] at hPk
        omega
    have hsplit : q = q.take k ++ q[k] :: q.drop (k + 1) := by
      conv_lhs => rw [← List.take_append_drop k q]
      rw [List.drop_eq_getElem_cons hkn]
    have hk1 : ((q.map H').take (k + 1)).sum = H' q[k] := by
      rw [List.sum_take_succ (q.map H') k (by simpa using hkn), hPk, zero_add, List.getElem_map]
    have hHr : H' q[k] = 1 := by
      have h1 := hnn (k + 1) (by omega)
      rw [hk1] at h1
      have h2 := hmax (k + 1) (by omega) (by omega)
      rw [hk1] at h2
      rcases hval q[k] with h | h | h <;> omega
    have hk1' : ((q.map H').take (k + 1)).sum = 1 := by
      rw [hk1, hHr]
    have hpm : (q.take k).map H' = (q.map H').take k := by simp
    have hmap : (q.drop (k + 1)).map H' = (q.map H').drop (k + 1) := by simp
    refine ⟨q.take k, q.drop (k + 1), q[k], hsplit, hHr, ?_, ?_, ?_⟩
    · rw [hpm]
      exact hPk
    · intro j hj
      have hj' : j ≤ k := by
        simp only [List.length_take] at hj
        omega
      rw [hpm, List.take_take, min_eq_left hj']
      exact hnn j (by omega)
    · intro j hj
      simp only [List.length_drop] at hj
      have hjle : k + 1 + j ≤ q.length := by omega
      have key := take_split (q.map H') (k + 1) j
      have hA := hnn (k + 1 + j) hjle
      have hB := hmax (k + 1 + j) (by omega) hjle
      rw [hmap]
      omega
  have blockUp : ∀ (p : List (Bool × Bool)), (∀ j, j ≤ p.length → 0 ≤ ((p.map H).take j).sum) → (p.map H).sum = 0 →
      ∀ (c g : Bool) (t w : List Bool), ∃ h : Bool,
        (p.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F ([g], w, none) = ([h], w.drop (p.countP fun q : Bool × Bool => !q.1 && !q.2), none) ∧
        ((p ++ [(false, c)]).flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F (g :: t, w, none) =
          (if c then (h :: h :: t, w.drop (p.countP fun q : Bool × Bool => !q.1 && !q.2), none)
            else ((w.drop (p.countP fun q : Bool × Bool => !q.1 && !q.2)).headD false :: h :: t, (w.drop (p.countP fun q : Bool × Bool => !q.1 && !q.2)).drop 1, none)) := by
    intro p hnn hsum c g t w
    obtain ⟨s1, w1, h1, hl1, hw1⟩ := block p [g] w (by
      intro j hj
      have h3 := hnn j hj
      simp
      linarith)
    have hs1 : s1.length = 1 := by
      have h4 : (s1.length : ℤ) = 1 := by
        rw [hl1, hsum]
        simp
      omega
    obtain ⟨h, rfl⟩ := List.length_eq_one_iff.mp hs1
    refine ⟨h, ?_, ?_⟩
    · have e1 := h1 []
      simp only [List.append_nil] at e1
      rw [e1, hw1]
    · have e2 := h1 t
      simp only [List.singleton_append] at e2
      rw [List.flatMap_append, List.foldl_append, e2, hw1, hF]
      cases c <;> rfl

  obtain ⟨p, s, r, hq, hr1, hp0, hpn, hsn⟩ := split H hH' q hnn hpos
  obtain ⟨a, c⟩ := r
  have ha : a = false := by
    cases a with
    | false => rfl
    | true => cases c <;> simp [hH'] at hr1
  subst ha
  refine ⟨p, s, c, hq, hp0, hpn, hsn, ?_⟩
  have e : (P ++ p ++ [(false, c)]).flatMap (fun r : Bool × Bool => [r.1, r.2]) =
      P.flatMap (fun r : Bool × Bool => [r.1, r.2]) ++ ((p ++ [(false, c)]).flatMap (fun r : Bool × Bool => [r.1, r.2])) := by
    simp [List.flatMap_append, List.append_assoc]
  obtain ⟨h, hA, hB⟩ := blockUp p hpn hp0 c g t w
  rw [e, List.foldl_append, hP, hB, hA]
  rfl

end MPP.Solutions.Pnp399

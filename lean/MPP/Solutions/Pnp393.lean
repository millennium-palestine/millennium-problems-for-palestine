import Mathlib
import MPP.Solutions.Pnp212
import MPP.Solutions.Pnp336

namespace MPP.Solutions.Pnp393

theorem main : ∀ (S : List (Bool × Bool) → Bool → List Bool → Prop),
  (∀ (q : List (Bool × Bool)) (g : Bool) (w : List Bool), S q g w →
    0 < (q.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).sum →
    ∃ (p s : List (Bool × Bool)) (c : Bool),
      q = p ++ (false, c) :: s ∧
      (p.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).sum = 0 ∧
      (∀ j, j ≤ p.length → 0 ≤ ((p.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).take j).sum) ∧
      (∀ j, j ≤ s.length → 0 ≤ ((s.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).take j).sum) ∧
      S s (if c then ((p.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl MPP.Solutions.Pnp212.step212 ([g], w, none)).1.headD false
            else (w.drop (p.countP fun q : Bool × Bool => !q.1 && !q.2)).headD false)
          ((w.drop (p.countP fun q : Bool × Bool => !q.1 && !q.2)).drop (if c then 0 else 1))) →
  ∀ (q : List (Bool × Bool)) (g : Bool) (w : List Bool),
    (∀ j, j ≤ q.length → 0 ≤ ((q.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).take j).sum) →
    S q g w →
    ∃ (t : List (Bool × Bool)) (g' : Bool) (w' : List Bool),
      (t.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).sum = 0 ∧
      (∀ j, j ≤ t.length → 0 ≤ ((t.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).take j).sum) ∧
      S t g' w' ∧
      ((q.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl MPP.Solutions.Pnp212.step212 ([g], w, none)).1.headD false =
        ((t.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl MPP.Solutions.Pnp212.step212 ([g'], w', none)).1.headD false
  := by
  intro S hS
  obtain ⟨F, hF⟩ : ∃ F, F = MPP.Solutions.Pnp212.step212 := ⟨_, rfl⟩
  rw [← hF] at hS ⊢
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
  have topKey : ∀ (B : List (Bool × Bool)) (c : Bool) (R : List (Bool × Bool)) (g : Bool) (w : List Bool),
      (B.map H).sum = 0 → (∀ j, j ≤ B.length → 0 ≤ ((B.map H).take j).sum) →
      (∀ j, j ≤ R.length → 0 ≤ ((R.map H).take j).sum) →
      (((B ++ (false, c) :: R).flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F ([g], w, none)).1.headD false =
        ((R.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F
          ([if c then ((B.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F ([g], w, none)).1.headD false
            else (w.drop (B.countP fun q : Bool × Bool => !q.1 && !q.2)).headD false],
           (w.drop (B.countP fun q : Bool × Bool => !q.1 && !q.2)).drop (if c then 0 else 1), none)).1.headD false := by
    intro B c R g w hB hBn hR
    obtain ⟨s1, w1, h1, hl1, hw1⟩ := block B [g] w (by
      intro j hj
      have h3 := hBn j hj
      simp
      linarith)
    have hs1 : s1.length = 1 := by
      have h4 : (s1.length : ℤ) = 1 := by
        rw [hl1, hB]
        simp
      omega
    obtain ⟨h, rfl⟩ := List.length_eq_one_iff.mp hs1
    have e0 := h1 []
    simp only [List.append_nil, List.singleton_append] at e0
    have hRs : (0 : ℤ) ≤ (R.map H).sum := by
      have hlen : (R.map H).length ≤ R.length := by
        simp
      have := hR R.length (le_refl _)
      rwa [List.take_of_length_le hlen] at this
    rw [List.flatMap_append, List.flatMap_cons, List.foldl_append, List.foldl_append, e0, ← hw1]
    cases c
    · have e1 : List.foldl F ([h], w1, none) [false, false] = (w1.headD false :: [h], w1.drop 1, none) := by
        rw [hF]
        rfl
      rw [e1]
      obtain ⟨s', w', hs', hls', hws'⟩ := block R [w1.headD false] (w1.drop 1) (by
        intro j hj
        have h3 := hR j hj
        simp
        linarith)
      have R0 := hs' []
      simp only [List.append_nil] at R0
      have L0 := hs' [h]
      have hL : (w1.headD false :: [h]) = [w1.headD false] ++ [h] := rfl
      rw [hL, L0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [R0]
      rcases s' with _ | ⟨x, s''⟩
      · simp at hls'
        linarith
      · simp
    · have e1 : List.foldl F ([h], w1, none) [false, true] = (h :: [h], w1, none) := by
        rw [hF]
        rfl
      rw [e1]
      obtain ⟨s', w', hs', hls', hws'⟩ := block R [h] w1 (by
        intro j hj
        have h3 := hR j hj
        simp
        linarith)
      have R0 := hs' []
      simp only [List.append_nil] at R0
      have L0 := hs' [h]
      have hL : (h :: [h]) = [h] ++ [h] := rfl
      rw [hL, L0]
      simp only [eq_self_iff_true, if_true, ↓reduceIte, List.drop_zero, List.headD_cons]
      rw [R0]
      rcases s' with _ | ⟨x, s''⟩
      · simp at hls'
        linarith
      · simp

  have main : ∀ n : ℕ, ∀ (q : List (Bool × Bool)) (g : Bool) (w : List Bool), q.length ≤ n →
      (∀ j, j ≤ q.length → 0 ≤ ((q.map H).take j).sum) → S q g w →
      ∃ (t : List (Bool × Bool)) (g' : Bool) (w' : List Bool),
        (t.map H).sum = 0 ∧ (∀ j, j ≤ t.length → 0 ≤ ((t.map H).take j).sum) ∧ S t g' w' ∧
        ((q.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F ([g], w, none)).1.headD false =
          ((t.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F ([g'], w', none)).1.headD false := by
    intro n
    induction n with
    | zero =>
      intro q g w hlen hnn hSq
      have hq : q = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hq
      exact ⟨[], g, w, by simp, by simp, hSq, rfl⟩
    | succ n ih =>
      intro q g w hlen hnn hSq
      by_cases h0 : (q.map H).sum = 0
      · exact ⟨q, g, w, h0, hnn, hSq, rfl⟩
      · have hl : (q.map H).length ≤ q.length := by simp
        have hTot := hnn q.length (le_refl _)
        rw [List.take_of_length_le hl] at hTot
        have hpos : 0 < (q.map H).sum := lt_of_le_of_ne hTot (Ne.symm h0)
        obtain ⟨p, s, c, hq, hp0, hpn, hsn, hSs⟩ := hS q g w hSq hpos
        have hsl : s.length ≤ n := by
          rw [hq] at hlen
          simp at hlen
          omega
        obtain ⟨t, g', w', ht0, htn, hSt, heq⟩ := ih s _ _ hsl hsn hSs
        refine ⟨t, g', w', ht0, htn, hSt, ?_⟩
        rw [hq, topKey p c s g w hp0 hpn hsn]
        exact heq
  intro q g w hnn hSq
  exact main q.length q g w le_rfl hnn hSq

end MPP.Solutions.Pnp393

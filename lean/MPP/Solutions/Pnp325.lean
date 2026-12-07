import Mathlib
import MPP.Solutions.Pnp201
import MPP.Solutions.Pnp211
import MPP.Solutions.Pnp212

namespace MPP.Solutions.Pnp325

theorem main : ∀ (F : List Bool × List Bool × Option Bool → Bool → List Bool × List Bool × Option Bool), F = (fun (st : List Bool × List Bool × Option Bool) (b : Bool) => match st.2.2 with | none => (st.1, st.2.1, some b) | some a => if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none) else (st.1, st.2.1, none)) else (if b then (st.1.headD false :: st.1, st.2.1, none) else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) →
  ∀ (Rel : List (Bool × Bool) → List Bool → Bool → Bool → Prop),
  (∀ (q : List (Bool × Bool)) (T : List Bool) (v g : Bool), Rel q T v g ↔ ∃ w : List Bool, w.length = q.countP (fun x : Bool × Bool => !x.1 && !x.2) ∧ ∃ w' : List Bool, (q.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F (v :: T, w, none) = (g :: T, w', none)) →
  ∀ (q : List (Bool × Bool)),
  (∀ j, j ≤ q.length → 0 ≤ ((q.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).take j).sum) →
  (q.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).sum = 0 →
  ∀ (t t' : List Bool) (v g : Bool), Rel q t v g → Rel q t' v g
  := by
  intro F hF Rel hRel q hnn hsum t t' v g h
  rw [hRel] at h ⊢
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
  obtain ⟨w, hwlen, w', hfold⟩ := h
  obtain ⟨s1, w1, h1, hl1, hw1⟩ := block q [v] w (by
    intro j hj
    have h3 := hnn j hj
    simp
    linarith)
  have hs1 : s1.length = 1 := by
    have h4 : (s1.length : ℤ) = 1 := by
      rw [hl1, hsum]
      simp
    omega
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hs1
  have e1 := h1 t
  have e2 := h1 t'
  simp only [List.singleton_append] at e1 e2
  rw [hfold] at e1
  simp only [Prod.mk.injEq, List.cons.injEq, eq_self_iff_true, true_and, and_true] at e1
  obtain ⟨rfl, rfl⟩ := e1
  exact ⟨w, hwlen, _, e2⟩

end MPP.Solutions.Pnp325

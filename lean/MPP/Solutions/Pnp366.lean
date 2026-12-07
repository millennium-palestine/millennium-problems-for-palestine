import Mathlib

namespace MPP.Solutions.Pnp366

theorem main : ∀ (F : List Bool × List Bool × Option Bool → Bool → List Bool × List Bool × Option Bool),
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
      ((p.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F (s, w', none)).1
  := by
  intro F hF p
  have pairEq : ∀ (s w w' : List Bool) (r : Bool × Bool), (r = (false, false) → w.getD 0 false = w'.getD 0 false) →
      ∃ s1, ([r.1, r.2] : List Bool).foldl F (s, w, none) = (s1, w.drop ([r].countP fun q : Bool × Bool => !q.1 && !q.2), none) ∧
        ([r.1, r.2] : List Bool).foldl F (s, w', none) = (s1, w'.drop ([r].countP fun q : Bool × Bool => !q.1 && !q.2), none) := by
    intro s w w' r cond
    obtain ⟨a, c⟩ := r
    rw [hF]
    cases a <;> cases c
    · have h0 := cond rfl
      have hh : w.headD false = w'.headD false := by
        rcases w with _ | ⟨x, w⟩ <;> rcases w' with _ | ⟨y, w'⟩ <;> simp_all [List.getD]
      refine ⟨w.headD false :: s, rfl, ?_⟩
      rw [hh]
      rfl
    · exact ⟨s.headD false :: s, rfl, rfl⟩
    · exact ⟨s, rfl, rfl⟩
    · exact ⟨(!(s.headD false && (s.drop 1).headD false)) :: s.drop 2, rfl, rfl⟩
  induction p with
  | nil => intro s w w' _; simp
  | cons r p ih =>
    intro s w w' hag
    have hc : (r :: p).countP (fun q : Bool × Bool => !q.1 && !q.2) =
        [r].countP (fun q : Bool × Bool => !q.1 && !q.2) + p.countP (fun q : Bool × Bool => !q.1 && !q.2) := by
      simp [List.countP_cons]
      omega
    have hcond : r = (false, false) → w.getD 0 false = w'.getD 0 false := by
      intro hr
      apply hag 0
      rw [hc, hr]
      simp
    obtain ⟨s1, h1, h1'⟩ := pairEq s w w' r hcond
    have hag' : ∀ i, i < p.countP (fun q : Bool × Bool => !q.1 && !q.2) →
        (w.drop ([r].countP fun q : Bool × Bool => !q.1 && !q.2)).getD i false =
          (w'.drop ([r].countP fun q : Bool × Bool => !q.1 && !q.2)).getD i false := by
      intro i hi
      have h5 := hag ([r].countP (fun q : Bool × Bool => !q.1 && !q.2) + i) (by omega)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop] at h5 ⊢
      exact h5
    simp only [List.flatMap_cons, List.foldl_append]
    rw [h1, h1']
    exact ih s1 _ _ hag'

end MPP.Solutions.Pnp366

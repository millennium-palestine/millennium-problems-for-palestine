import Mathlib

namespace MPP.Solutions.Pnp293

theorem main : ∀ (F : List Bool × List Bool × Option Bool → Bool → List Bool × List Bool × Option Bool), F = (fun (st : List Bool × List Bool × Option Bool) (b : Bool) => match st.2.2 with | none => (st.1, st.2.1, some b) | some a => if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none) else (st.1, st.2.1, none)) else (if b then (st.1.headD false :: st.1, st.2.1, none) else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) →
  ∀ (H : Bool × Bool → ℤ), H = (fun r => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1) →
  ∀ r : Bool × Bool, H r = 0 → ∀ (v g : Bool) (t : List Bool),
    (∃ w : List Bool, w.length = [r].countP (fun x => !x.1 && !x.2) ∧ ∃ w' : List Bool,
      ([r].flatMap fun x : Bool × Bool => [x.1, x.2]).foldl F (v :: t, w, none) = (g :: t, w', none)) ↔
    (r = (true, false) ∧ g = v) := by
  intro F hF H hH r hr v g t
  subst hF
  subst hH
  obtain ⟨a, c⟩ := r
  cases a <;> cases c
  all_goals try (simp at hr; done)
  constructor
  · rintro ⟨w, hw, w', hw'⟩
    have hw0 : w = [] := by
      have hl : w.length = 0 := by simpa using hw
      exact List.eq_nil_of_length_eq_zero hl
    subst hw0
    change (v :: t, [], none) = (g :: t, w', none) at hw'
    have hg : v = g := (List.cons.inj (congrArg Prod.fst hw')).1
    exact ⟨rfl, hg.symm⟩
  · rintro ⟨-, rfl⟩
    refine ⟨[], by simp, [], ?_⟩
    rfl

end MPP.Solutions.Pnp293

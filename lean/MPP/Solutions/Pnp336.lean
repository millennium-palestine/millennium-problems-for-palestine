import Mathlib
import MPP.Solutions.Pnp294
import MPP.Solutions.Pnp332

namespace MPP.Solutions.Pnp336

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
    MPP.Solutions.Pnp294.main (fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1)
      (fun r => rfl) q hnn hpos
  obtain ⟨a, c⟩ := r
  have ha : a = false := by
    simp only at hr
    cases a <;> cases c <;> simp_all
  subst ha
  subst hq
  refine ⟨p, s, c, rfl, hp0, hpn, hsn, ?_⟩
  exact MPP.Solutions.Pnp332.main F hF p c s hp0 hpn hsn g w

end MPP.Solutions.Pnp336

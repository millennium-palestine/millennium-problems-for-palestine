import Mathlib
import MPP.Solutions.Pnp201

namespace MPP.Solutions.Pnp324

theorem main : ∀ (F : List Bool × List Bool × Option Bool → Bool → List Bool × List Bool × Option Bool), F = (fun (st : List Bool × List Bool × Option Bool) (b : Bool) => match st.2.2 with | none => (st.1, st.2.1, some b) | some a => if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none) else (st.1, st.2.1, none)) else (if b then (st.1.headD false :: st.1, st.2.1, none) else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) →
    ∀ (Rel : List (Bool × Bool) → List Bool → Bool → Bool → Prop),
    (∀ (q : List (Bool × Bool)) (T : List Bool) (v g : Bool), Rel q T v g ↔ ∃ w : List Bool, w.length = q.countP (fun x : Bool × Bool => !x.1 && !x.2) ∧ ∃ w' : List Bool, (q.flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F (v :: T, w, none) = (g :: T, w', none)) →
    ∀ (p s : List (Bool × Bool)),
    (∀ j, j ≤ p.length → 0 ≤ ((p.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).take j).sum) →
    (p.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).sum = 0 →
    (∀ j, j ≤ s.length → 0 ≤ ((s.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).take j).sum) →
    (s.map fun r : Bool × Bool => if r.1 && r.2 then (-1 : ℤ) else if r.1 then 0 else 1).sum = 0 →
    (∀ (T T' : List Bool) (u g : Bool), Rel p T u g → Rel p T' u g) →
    (∀ (T T' : List Bool) (u g : Bool), Rel s T u g → Rel s T' u g) →
    ∀ (t t' : List Bool) (v g : Bool), Rel (p ++ s) t v g → Rel (p ++ s) t' v g := by
  intro F hF Rel hRel p s hp0 hpS hs0 hsS hRp hRs t t' v g hR
  obtain ⟨g1, h1, h2⟩ :=
    (MPP.Solutions.Pnp201.main F hF p s hp0 hpS hs0 hsS t v g).mp ((hRel (p ++ s) t v g).mp hR)
  have h1' : Rel p t' v g1 := hRp t t' v g1 ((hRel p t v g1).mpr h1)
  have h2' : Rel s t' g1 g := hRs t t' g1 g ((hRel s t g1 g).mpr h2)
  exact (hRel (p ++ s) t' v g).mpr
    ((MPP.Solutions.Pnp201.main F hF p s hp0 hpS hs0 hsS t' v g).mpr
      ⟨g1, (hRel p t' v g1).mp h1', (hRel s t' g1 g).mp h2'⟩)

end MPP.Solutions.Pnp324

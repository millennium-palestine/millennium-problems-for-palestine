import Mathlib

namespace MPP.Solutions.Pnp423

theorem main : ∀ (k : ℕ) (st : List Bool × List Bool × Option Bool), st.2.2 = none →
    (List.replicate k [true, false]).flatten.foldl (fun (st : List Bool × List Bool × Option Bool) (b : Bool) =>
      match st.2.2 with
      | none => (st.1, st.2.1, some b)
      | some a =>
        if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
          else (st.1, st.2.1, none))
        else (if b then (st.1.headD false :: st.1, st.2.1, none)
          else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) st = st
  := by
  intro k st hst
  have step : ∀ s : List Bool × List Bool × Option Bool, s.2.2 = none →
      ([true, false] : List Bool).foldl (fun (st : List Bool × List Bool × Option Bool) (b : Bool) =>
        match st.2.2 with
        | none => (st.1, st.2.1, some b)
        | some a =>
          if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
            else (st.1, st.2.1, none))
          else (if b then (st.1.headD false :: st.1, st.2.1, none)
            else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) s = s := by
    intro s hs
    obtain ⟨x, y, z⟩ := s
    cases z with
    | none => rfl
    | some a => simp at hs
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.foldl_append, step st hst, ih]

end MPP.Solutions.Pnp423

import Mathlib

namespace MPP.Solutions.Pnp389

/-- One instruction step of the pnp-133 fold: the state is (top stack, witness stream, pending bit). -/
def step388 (st : List Bool × List Bool × Option Bool) (b : Bool) :
    List Bool × List Bool × Option Bool :=
  match st.2.2 with
  | none => (st.1, st.2.1, some b)
  | some a =>
    if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
      else (st.1, st.2.1, none))
    else (if b then (st.1.headD false :: st.1, st.2.1, none)
      else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))

/-- A block run consumes exactly one witness bit per leaf, so the stream beyond the
witness is untouched and the output stack does not depend on it. -/
theorem cons_run : ∀ (q : List (Bool × Bool)) (st1 w r : List Bool),
    q.countP (fun x : Bool × Bool => !x.1 && !x.2) = w.length →
    (q.flatMap fun x : Bool × Bool => [x.1, x.2]).foldl step388 (st1, w ++ r, none) =
      (((q.flatMap fun x : Bool × Bool => [x.1, x.2]).foldl step388 (st1, w, none)).1, r, none)
  | [], st1, w, r, hw => by
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by simp at hw; omega)
    subst hw0
    simp
  | (a, b) :: q, st1, w, r, hw => by
    rw [List.flatMap_cons, List.foldl_append, List.foldl_append]
    cases a <;> cases b
    · simp only [List.countP_cons] at hw
      cases w with
      | nil => simp at hw
      | cons w0 w' =>
        have hw' : q.countP (fun x : Bool × Bool => !x.1 && !x.2) = w'.length := by
          simp at hw
          omega
        simp [step388]
        exact cons_run q (w0 :: st1) w' r hw'
    · simp only [List.countP_cons] at hw
      simpa [step388] using cons_run q (st1.headD false :: st1) w r (by simpa using hw)
    · simp only [List.countP_cons] at hw
      simpa [step388] using cons_run q st1 w r (by simpa using hw)
    · simp only [List.countP_cons] at hw
      simpa [step388] using cons_run q ((!(st1.headD false && (st1.drop 1).headD false)) :: st1.drop 2) w r (by simpa using hw)

theorem chain : ∀ n : ℕ, ∀ (s : ℕ → Bool) (B : ℕ → List (Bool × Bool)),
    (∀ k, k < n → ∃ w : List Bool, w.length = (B k).countP (fun q : Bool × Bool => !q.1 && !q.2) ∧
      ∃ w' : List Bool, ((B k).flatMap fun r : Bool × Bool => [r.1, r.2]).foldl step388 ([s k], w, none) =
        ([s (k + 1)], w', none)) →
    ∃ W : List Bool, W.length = ((List.range n).flatMap B).countP (fun q : Bool × Bool => !q.1 && !q.2) ∧
      ∃ W' : List Bool, (((List.range n).flatMap B).flatMap fun r : Bool × Bool => [r.1, r.2]).foldl step388
        ([s 0], W, none) = ([s n], W', none)
  | 0, s, B, _ => by
    refine ⟨[], by simp, [], by simp⟩
  | n + 1, s, B, h => by
    obtain ⟨WX, hWX, W'X, hX⟩ := chain n s B (fun k hk => h k (by omega))
    obtain ⟨wY, hwY, W'Y, hY⟩ := h n (by omega)
    refine ⟨WX ++ wY, ?_, W'Y, ?_⟩
    · simp [List.range_succ, List.flatMap_append, List.countP_append, hWX, hwY]
    · have hsplit : (((List.range (n + 1)).flatMap B).flatMap fun r : Bool × Bool => [r.1, r.2]) =
          (((List.range n).flatMap B).flatMap fun r : Bool × Bool => [r.1, r.2]) ++
            ((B n).flatMap fun r : Bool × Bool => [r.1, r.2]) := by
        simp [List.range_succ, List.flatMap_append]
      rw [hsplit, List.foldl_append, cons_run _ _ _ _ hWX.symm, hX]
      exact hY

/-- The prefix up to a boundary is the concatenation of the boundary blocks. -/
theorem take_eq (q : List (Bool × Bool)) (p : ℕ → ℕ) (hp : ∀ k, p k ≤ p (k + 1)) (hp0 : p 0 = 0) :
    ∀ n : ℕ, q.take (p n) = (List.range n).flatMap (fun k => (q.drop (p k)).take (p (k + 1) - p k))
  | 0 => by simp [hp0]
  | n + 1 => by
    have hd : p (n + 1) = p n + (p (n + 1) - p n) := by have := hp n; omega
    rw [hd, List.take_add, take_eq q p hp hp0 n, List.range_succ, List.flatMap_append]
    simp

theorem main : ∀ (F : List Bool × List Bool × Option Bool → Bool → List Bool × List Bool × Option Bool),
    F = (fun st b => match st.2.2 with
      | none => (st.1, st.2.1, some b)
      | some a =>
        if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
          else (st.1, st.2.1, none))
        else (if b then (st.1.headD false :: st.1, st.2.1, none)
          else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) →
    ∀ (q : List (Bool × Bool)) (p : ℕ → ℕ) (n : ℕ) (s : ℕ → Bool),
      (∀ k, p k ≤ p (k + 1)) → p 0 = 0 →
      (∀ k, k < n → ∃ w : List Bool,
        w.length = ((q.drop (p k)).take (p (k + 1) - p k)).countP (fun q : Bool × Bool => !q.1 && !q.2) ∧
        ∃ w' : List Bool, (((q.drop (p k)).take (p (k + 1) - p k)).flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F
          ([s k], w, none) = ([s (k + 1)], w', none)) →
      ∃ W : List Bool, W.length = (q.take (p n)).countP (fun q : Bool × Bool => !q.1 && !q.2) ∧
        ∃ W' : List Bool, ((q.take (p n)).flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F
          ([s 0], W, none) = ([s n], W', none) := by
  intro F hF q p n s hp hp0 h
  have hF' : F = step388 := hF
  subst hF'
  rw [take_eq q p hp hp0 n]
  exact chain n s (fun k => (q.drop (p k)).take (p (k + 1) - p k)) h

end MPP.Solutions.Pnp389

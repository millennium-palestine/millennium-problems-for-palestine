import Mathlib

namespace MPP.Solutions.Pnp390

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

theorem take_eq (q : List (Bool × Bool)) (p : ℕ → ℕ) (hp : ∀ k, p k ≤ p (k + 1)) (hp0 : p 0 = 0) :
    ∀ n : ℕ, q.take (p n) = (List.range n).flatMap (fun k => (q.drop (p k)).take (p (k + 1) - p k))
  | 0 => by simp [hp0]
  | n + 1 => by
    have hd : p (n + 1) = p n + (p (n + 1) - p n) := by have := hp n; omega
    rw [hd, List.take_add, take_eq q p hp hp0 n, List.range_succ, List.flatMap_append]
    simp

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

theorem blocks390 (q : List (Bool × Bool)) (p : ℕ → ℕ) (hp : ∀ k, p k ≤ p (k + 1)) (hp0 : p 0 = 0)
    (n : ℕ) (s : ℕ → Bool)
    (h : ∀ k, k < n → ∃ w : List Bool,
      w.length = ((q.drop (p k)).take (p (k + 1) - p k)).countP (fun q : Bool × Bool => !q.1 && !q.2) ∧
      ∃ w' : List Bool, (((q.drop (p k)).take (p (k + 1) - p k)).flatMap fun r : Bool × Bool => [r.1, r.2]).foldl
        step388 ([s k], w, none) = ([s (k + 1)], w', none)) :
    ∃ W : List Bool, W.length = (q.take (p n)).countP (fun q : Bool × Bool => !q.1 && !q.2) ∧
      ∃ W' : List Bool, ((q.take (p n)).flatMap fun r : Bool × Bool => [r.1, r.2]).foldl step388
        ([s 0], W, none) = ([s n], W', none) := by
  rw [take_eq q p hp hp0 n]
  exact chain n s (fun k => (q.drop (p k)).take (p (k + 1) - p k)) h

/-- One step of the Boolean table: `S.1` marks state false reachable, `S.2` marks state true. -/
def phi (c : ℕ → ℕ → Bool × Bool → Bool) (p : ℕ → ℕ) (S : Bool × Bool) (k : ℕ) : Bool × Bool :=
  ((S.1 && c (p k) (p (k + 1)) (false, false)) || (S.2 && c (p k) (p (k + 1)) (true, false)),
   (S.1 && c (p k) (p (k + 1)) (false, true)) || (S.2 && c (p k) (p (k + 1)) (true, true)))

theorem phi_fst (c : ℕ → ℕ → Bool × Bool → Bool) (p : ℕ → ℕ) (S : Bool × Bool) (k : ℕ) :
    (phi c p S k).1 = true ↔
      ((S.1 = true ∧ c (p k) (p (k + 1)) (false, false) = true) ∨
        (S.2 = true ∧ c (p k) (p (k + 1)) (true, false) = true)) := by
  simp [phi, Bool.or_eq_true, Bool.and_eq_true]

theorem phi_snd (c : ℕ → ℕ → Bool × Bool → Bool) (p : ℕ → ℕ) (S : Bool × Bool) (k : ℕ) :
    (phi c p S k).2 = true ↔
      ((S.1 = true ∧ c (p k) (p (k + 1)) (false, true) = true) ∨
        (S.2 = true ∧ c (p k) (p (k + 1)) (true, true) = true)) := by
  simp [phi, Bool.or_eq_true, Bool.and_eq_true]

theorem dp_spec (c : ℕ → ℕ → Bool × Bool → Bool) (p : ℕ → ℕ) (v : Bool) : ∀ n : ℕ,
    (((List.range n).foldl (phi c p) (!v, v)).1 = true ↔
      ∃ s : ℕ → Bool, s 0 = v ∧ s n = false ∧ ∀ k, k < n → c (p k) (p (k + 1)) (s k, s (k + 1)) = true) ∧
    (((List.range n).foldl (phi c p) (!v, v)).2 = true ↔
      ∃ s : ℕ → Bool, s 0 = v ∧ s n = true ∧ ∀ k, k < n → c (p k) (p (k + 1)) (s k, s (k + 1)) = true)
  | 0 => by
    cases v
    · refine ⟨⟨fun _ => ⟨fun _ => false, rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩,
        fun _ => rfl⟩, ⟨fun h => by simp at h, fun ⟨s, h0, h1, _⟩ => by simp_all⟩⟩
    · refine ⟨⟨fun h => by simp at h, fun ⟨s, h0, h1, _⟩ => by simp_all⟩,
        ⟨fun _ => ⟨fun _ => true, rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩,
          fun _ => rfl⟩⟩
  | n + 1 => by
    obtain ⟨ihF, ihT⟩ := dp_spec c p v n
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    constructor
    · rw [phi_fst]
      constructor
      · rintro (⟨h1, hc⟩ | ⟨h2, hc⟩)
        · obtain ⟨s, h0, hsn, hch⟩ := ihF.mp h1
          refine ⟨fun k => if k = n + 1 then false else s k, ?_, ?_, ?_⟩
          · simp [h0]
          · simp
          · intro k hk
            by_cases hkn : k = n
            · subst hkn
              simp [hsn, hc]
            · have hk' : k < n := by omega
              simp only [show k ≠ n + 1 by omega, show k + 1 ≠ n + 1 by omega, if_false]
              exact hch k hk'
        · obtain ⟨s, h0, hsn, hch⟩ := ihT.mp h2
          refine ⟨fun k => if k = n + 1 then false else s k, ?_, ?_, ?_⟩
          · simp [h0]
          · simp
          · intro k hk
            by_cases hkn : k = n
            · subst hkn
              simp [hsn, hc]
            · have hk' : k < n := by omega
              simp only [show k ≠ n + 1 by omega, show k + 1 ≠ n + 1 by omega, if_false]
              exact hch k hk'
      · rintro ⟨s, h0, hsn, hch⟩
        have hlast := hch n (by omega)
        cases hsn' : s n
        · left
          refine ⟨ihF.mpr ⟨s, h0, hsn', fun k hk => hch k (by omega)⟩, ?_⟩
          rw [hsn', hsn] at hlast
          exact hlast
        · right
          refine ⟨ihT.mpr ⟨s, h0, hsn', fun k hk => hch k (by omega)⟩, ?_⟩
          rw [hsn', hsn] at hlast
          exact hlast
    · rw [phi_snd]
      constructor
      · rintro (⟨h1, hc⟩ | ⟨h2, hc⟩)
        · obtain ⟨s, h0, hsn, hch⟩ := ihF.mp h1
          refine ⟨fun k => if k = n + 1 then true else s k, ?_, ?_, ?_⟩
          · simp [h0]
          · simp
          · intro k hk
            by_cases hkn : k = n
            · subst hkn
              simp [hsn, hc]
            · have hk' : k < n := by omega
              simp only [show k ≠ n + 1 by omega, show k + 1 ≠ n + 1 by omega, if_false]
              exact hch k hk'
        · obtain ⟨s, h0, hsn, hch⟩ := ihT.mp h2
          refine ⟨fun k => if k = n + 1 then true else s k, ?_, ?_, ?_⟩
          · simp [h0]
          · simp
          · intro k hk
            by_cases hkn : k = n
            · subst hkn
              simp [hsn, hc]
            · have hk' : k < n := by omega
              simp only [show k ≠ n + 1 by omega, show k + 1 ≠ n + 1 by omega, if_false]
              exact hch k hk'
      · rintro ⟨s, h0, hsn, hch⟩
        have hlast := hch n (by omega)
        cases hsn' : s n
        · left
          refine ⟨ihF.mpr ⟨s, h0, hsn', fun k hk => hch k (by omega)⟩, ?_⟩
          rw [hsn', hsn] at hlast
          exact hlast
        · right
          refine ⟨ihT.mpr ⟨s, h0, hsn', fun k hk => hch k (by omega)⟩, ?_⟩
          rw [hsn', hsn] at hlast
          exact hlast

theorem main : ∀ (F : List Bool × List Bool × Option Bool → Bool → List Bool × List Bool × Option Bool),
    F = (fun st b => match st.2.2 with
      | none => (st.1, st.2.1, some b)
      | some a =>
        if a then (if b then ((!(st.1.headD false && (st.1.drop 1).headD false)) :: st.1.drop 2, st.2.1, none)
          else (st.1, st.2.1, none))
        else (if b then (st.1.headD false :: st.1, st.2.1, none)
          else (st.2.1.headD false :: st.1, st.2.1.drop 1, none))) →
    ∀ (p : ℕ → ℕ) (X : ℕ → ℕ → Bool × Bool → Prop) (c : ℕ → ℕ → Bool × Bool → Bool)
      (q : List (Bool × Bool)),
      (∀ k, p k ≤ p (k + 1)) → p 0 = 0 →
      (∀ i j : ℕ, ∀ r : Bool × Bool, i ≤ j → (c i j r = true ↔ X i j r)) →
      (∀ i j : ℕ, ∀ r : Bool × Bool, X i j r → ∃ w : List Bool,
        w.length = ((q.drop i).take (j - i)).countP (fun q : Bool × Bool => !q.1 && !q.2) ∧
        ∃ w' : List Bool, (((q.drop i).take (j - i)).flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F
          ([r.1], w, none) = ([r.2], w', none)) →
      ∀ (n : ℕ) (v t : Bool),
      ((t = true ∧ ((List.range n).foldl (fun (S : Bool × Bool) (k : ℕ) =>
          ((S.1 && c (p k) (p (k + 1)) (false, false)) || (S.2 && c (p k) (p (k + 1)) (true, false)),
           (S.1 && c (p k) (p (k + 1)) (false, true)) || (S.2 && c (p k) (p (k + 1)) (true, true))))
          (!v, v)).2 = true) ∨
       (t = false ∧ ((List.range n).foldl (fun (S : Bool × Bool) (k : ℕ) =>
          ((S.1 && c (p k) (p (k + 1)) (false, false)) || (S.2 && c (p k) (p (k + 1)) (true, false)),
           (S.1 && c (p k) (p (k + 1)) (false, true)) || (S.2 && c (p k) (p (k + 1)) (true, true))))
          (!v, v)).1 = true)) →
      ∃ W : List Bool, W.length = (q.take (p n)).countP (fun q : Bool × Bool => !q.1 && !q.2) ∧
        ∃ W' : List Bool, ((q.take (p n)).flatMap fun r : Bool × Bool => [r.1, r.2]).foldl F
          ([v], W, none) = ([t], W', none) := by
  intro F hF p X c q hp hp0 hcX hX n v t hT
  have hF' : F = step388 := hF
  subst hF'
  have hdp : ∃ s : ℕ → Bool, s 0 = v ∧ s n = t ∧ ∀ k, k < n → c (p k) (p (k + 1)) (s k, s (k + 1)) = true := by
    rcases hT with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · obtain ⟨s, h0, hsn, hch⟩ := (dp_spec c p v n).2.mp h
      exact ⟨s, h0, hsn, hch⟩
    · obtain ⟨s, h0, hsn, hch⟩ := (dp_spec c p v n).1.mp h
      exact ⟨s, h0, hsn, hch⟩
  obtain ⟨s, h0, hsn, hch⟩ := hdp
  have hblk : ∀ k, k < n → ∃ w : List Bool,
      w.length = ((q.drop (p k)).take (p (k + 1) - p k)).countP (fun q : Bool × Bool => !q.1 && !q.2) ∧
      ∃ w' : List Bool, (((q.drop (p k)).take (p (k + 1) - p k)).flatMap fun r : Bool × Bool => [r.1, r.2]).foldl
        step388 ([s k], w, none) = ([s (k + 1)], w', none) := by
    intro k hk
    exact hX (p k) (p (k + 1)) (s k, s (k + 1))
      ((hcX (p k) (p (k + 1)) (s k, s (k + 1)) (hp k)).mp (hch k hk))
  obtain ⟨W, hW, W', hW'⟩ := blocks390 q p hp hp0 n s hblk
  rw [h0, hsn] at hW'
  exact ⟨W, hW, W', hW'⟩

end MPP.Solutions.Pnp390

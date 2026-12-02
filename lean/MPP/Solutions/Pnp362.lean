import Mathlib
import MPP.Defs.PvsNP
import MPP.Solutions.Pnp008
import MPP.Solutions.Pnp011
import MPP.Solutions.Pnp021
import MPP.Solutions.Pnp025
import MPP.Solutions.Pnp026
import MPP.Solutions.Pnp037
import MPP.Solutions.Pnp085

namespace MPP.Solutions.Pnp362

open MPP.PvsNP Computability Turing Turing.TM2.Stmt


/-- The shape test: the string is some `false` symbols followed by two free bits. Its length is
at least two, and once the leading `false`s are dropped at most two symbols remain. -/
def shapeL (w : List Bool) : Bool :=
  decide (2 ≤ w.length ∧ (w.dropWhile fun b => !b).length ≤ 2)

/-- The finite control. The first component counts the symbols read, capped at `2`. The second is
`0` while no `true` has been read; after that it counts the symbols from the first `true` on,
capped at `3`, where `3` means that the shape has already failed. -/
abbrev St := Fin 3 × Fin 4

/-- One symbol read. -/
def stepSt (s : St) (o : Option Bool) : St :=
  match o with
  | none => s
  | some c =>
    (⟨min (s.1.val + 1) 2, by omega⟩,
     ⟨if s.2.val = 0 then (if c then 1 else 0) else min (s.2.val + 1) 3, by split_ifs <;> omega⟩)

/-- The second component after reading the list `l` from the state `t`. -/
def tfin (t : ℕ) (l : List Bool) : ℕ :=
  if t = 0 then min (l.dropWhile fun b => !b).length 3 else min (t + l.length) 3

/-- Two stacks: `false` is the input, `true` the output. The state is `(st, nonEmpty)` where `st`
is as in `stepSt`, and `nonEmpty` records whether the last pop of the input returned a symbol. The
machine pops the input one symbol at a time. When the input is empty it pushes the shape test of
the state onto the output, then pops the (empty) input once more so that the state returns to
`initialState`, as `haltList` requires. -/
abbrev machine : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := St × Bool
  initialState := ((0, 0), false)
  m _ := pop false (fun v o => (stepSt v.1 o, o.isSome))
    (branch (fun v => v.2) (goto fun _ => ())
      (push true (fun v => decide (v.1.1.val = 2 ∧ v.1.2.val ≤ 2))
        (pop false (fun _ _ => ((0, 0), false)) halt)))

/-- Configuration with the label running, state `v`, input `l` and empty output. -/
def cfgOf (l : List Bool) (v : St × Bool) : machine.Cfg :=
  ⟨some (), v, fun k => cond k [] l⟩

theorem step_cons (c : Bool) (l : List Bool) (v : St × Bool) :
    machine.step (cfgOf (c :: l) v) = some (cfgOf l (stepSt v.1 (some c), true)) := by
  simp [FinTM2.step, cfgOf, machine, TM2.step, TM2.stepAux]
  congr 2
  funext k
  cases k <;> simp

theorem step_nil (v : St × Bool) :
    machine.step (cfgOf [] v) =
      some ⟨none, ((0, 0), false), fun k => cond k [decide (v.1.1.val = 2 ∧ v.1.2.val ≤ 2)] []⟩ := by
  simp [FinTM2.step, cfgOf, machine, TM2.step, TM2.stepAux, stepSt]
  congr 2
  funext k
  cases k <;> simp

theorem closed_nil (s : St) :
    decide (s.1.val = 2 ∧ s.2.val ≤ 2) =
      decide (min (s.1.val + ([] : List Bool).length) 2 = 2 ∧ tfin s.2.val [] ≤ 2) := by
  have h1 := s.1.isLt
  have h2 := s.2.isLt
  rw [decide_eq_decide]
  simp only [tfin, List.length_nil, add_zero, List.dropWhile_nil]
  constructor <;> intro h <;> split_ifs at * <;> omega

theorem closed_step (c : Bool) (l : List Bool) (s : St) :
    decide (min ((stepSt s (some c)).1.val + l.length) 2 = 2 ∧
        tfin (stepSt s (some c)).2.val l ≤ 2) =
      decide (min (s.1.val + (l.length + 1)) 2 = 2 ∧ tfin s.2.val (c :: l) ≤ 2) := by
  have h1 := s.1.isLt
  have h2 := s.2.isLt
  rw [decide_eq_decide]
  cases c <;> by_cases h0 : s.2.val = 0 <;>
    simp [stepSt, tfin, h0] <;> (try constructor) <;>
    (try intro h) <;> omega

theorem closed_init (a : List Bool) :
    decide (min (0 + a.length) 2 = 2 ∧ tfin 0 a ≤ 2) = shapeL a := by
  simp only [shapeL, tfin, if_true]
  rw [decide_eq_decide]
  constructor <;> intro h <;> omega

theorem run (l : List Bool) (s : St × Bool) :
    (flip bind machine.step)^[l.length + 1] (some (cfgOf l s)) =
      some ⟨none, ((0, 0), false),
        fun k => cond k [decide (min (s.1.1.val + l.length) 2 = 2 ∧ tfin s.1.2.val l ≤ 2)] []⟩ := by
  induction l generalizing s with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one]
    show machine.step (cfgOf [] s) = _
    rw [step_nil s, closed_nil s.1]
    rfl
  | cons c l ih =>
    rw [List.length_cons, Nat.add_succ, Function.iterate_succ_apply]
    rw [show (flip bind machine.step) (some (cfgOf (c :: l) s)) =
        some (cfgOf l (stepSt s.1 (some c), true)) from step_cons c l s]
    rw [ih (stepSt s.1 (some c), true)]
    rw [closed_step c l s.1]

theorem init_eq (a : List Bool) :
    initList machine a = cfgOf a ((0, 0), false) := by
  simp [initList, cfgOf, machine]
  congr 1
  funext k
  cases k <;> simp

theorem halt_eq (b : Bool) :
    haltList machine [b] = ⟨none, ((0, 0), false), fun k => cond k [b] []⟩ := by
  simp [haltList, machine]
  congr 1
  funext k
  cases k <;> simp

theorem inP : InP shapeL := by
  refine ⟨{ tm := machine
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + 1
            outputsFun := fun a => ?_ }⟩
  refine ⟨⟨a.length + 1, ?_⟩, ?_⟩
  · show (flip bind machine.step)^[a.length + 1]
        (some (initList machine (List.map (Equiv.refl Bool).invFun (id a)))) =
      Option.map (haltList machine)
        (some (List.map (Equiv.refl Bool).invFun (encodeBool (shapeL a))))
    have h : List.map (Equiv.refl Bool).invFun (id a) = a := by simp
    have h2 : List.map (Equiv.refl Bool).invFun (encodeBool (shapeL a)) =
        [shapeL a] := by
      simp [encodeBool]
    simp only [h, h2]
    rw [init_eq, run a ((0, 0), false), Option.map_some, halt_eq]
    exact congrArg (fun b => some (⟨none, ((0, 0), false), fun k => cond k [b] []⟩ :
      machine.Cfg)) (closed_init a)
  · simp

theorem split_zeros (w : List Bool) :
    ∃ k : ℕ, w = List.replicate k false ++ w.dropWhile fun b => !b := by
  induction w with
  | nil => exact ⟨0, by simp⟩
  | cons a w ih =>
    obtain ⟨k, hk⟩ := ih
    cases a with
    | false => exact ⟨k + 1, by simpa [List.replicate_succ] using hk⟩
    | true => exact ⟨0, by simp⟩

theorem shapeL_iff (w : List Bool) :
    shapeL w = true ↔ ∃ (k : ℕ) (f1 f2 : Bool), w = List.replicate k false ++ [f1, f2] := by
  constructor
  · intro h
    simp only [shapeL, decide_eq_true_eq] at h
    obtain ⟨k, hk⟩ := split_zeros w
    generalize hd : w.dropWhile (fun b => !b) = d at hk h
    obtain ⟨hlen, hd2⟩ := h
    rcases d with _ | ⟨x, _ | ⟨y, _ | ⟨z, r⟩⟩⟩
    · have hk2 : 2 ≤ k := by
        subst hk
        simpa using hlen
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      refine ⟨j, false, false, ?_⟩
      rw [hk, List.replicate_add]
      simp
    · have hk1 : 1 ≤ k := by
        subst hk
        simp at hlen
        omega
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine ⟨j, false, x, ?_⟩
      rw [hk, List.replicate_succ']
      simp
    · exact ⟨k, x, y, by simpa using hk⟩
    · simp at hd2
  · rintro ⟨k, f1, f2, rfl⟩
    simp only [shapeL, decide_eq_true_eq]
    refine ⟨by simp, ?_⟩
    have hdrop : ∀ j : ℕ, (List.replicate j false ++ [f1, f2]).dropWhile (fun b => !b) =
        [f1, f2].dropWhile (fun b => !b) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => simp [List.replicate_succ, List.dropWhile_cons, ih]
    rw [hdrop k]
    exact List.length_dropWhile_le _ _


theorem liftPair : ∀ S : Lang, InP S →
    ∃ L : Lang, InP L ∧
      ∀ z : List Bool, L z = true ↔ ∃ (x w : List Bool), z = pair x w ∧ S w = true := by
  intro S hS
  obtain ⟨d, ⟨hd⟩, hdeq⟩ := MPP.Solutions.Pnp021.main
  obtain ⟨e, ⟨he⟩, heeq⟩ := MPP.Solutions.Pnp025.main
  obtain ⟨p, ⟨hp⟩, hpeq⟩ := MPP.Solutions.Pnp026.main d e ⟨hd⟩ ⟨he⟩
  obtain ⟨q, ⟨hq⟩, hqeq⟩ := MPP.Solutions.Pnp026.main id p MPP.Solutions.Pnp037.main ⟨hp⟩
  obtain ⟨L0, hL0, hL0eq⟩ := MPP.Solutions.Pnp085.main
  have hV : InP (fun z => L0 (q z)) := MPP.Solutions.Pnp008.main L0 q hL0 hq
  have hSe : InP (fun z => S (e z)) := MPP.Solutions.Pnp008.main S e hS he
  have hAnd := MPP.Solutions.Pnp011.main (fun z => L0 (q z)) (fun z => S (e z)) hV hSe
  refine ⟨fun z => L0 (q z) && S (e z), hAnd, fun z => ?_⟩
  constructor
  · intro h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have h3 : pair (d z) (e z) = z := by
      simpa [hqeq, hpeq, hL0eq] using h1
    exact ⟨d z, e z, h3.symm, h2⟩
  · rintro ⟨x, w, rfl, hw⟩
    simp only [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · simp [hqeq, hpeq, hL0eq, hdeq, heeq]
    · simp [heeq, hw]


theorem main : ∃ L : Lang, InP L ∧
    ∀ z : List Bool, L z = true ↔
      ∃ (x : List Bool) (k : ℕ) (f1 f2 : Bool), z = pair x (List.replicate k false ++ [f1, f2]) := by
  obtain ⟨L, hL, hiff⟩ := liftPair shapeL inP
  refine ⟨L, hL, fun z => ?_⟩
  rw [hiff z]
  constructor
  · rintro ⟨x, w, rfl, hw⟩
    obtain ⟨k, f1, f2, rfl⟩ := (shapeL_iff w).mp hw
    exact ⟨x, k, f1, f2, rfl⟩
  · rintro ⟨x, k, f1, f2, rfl⟩
    exact ⟨x, _, rfl, (shapeL_iff _).mpr ⟨k, f1, f2, rfl⟩⟩

end MPP.Solutions.Pnp362

import Mathlib
import MPP.Defs.PvsNP
import MPP.Solutions.Pnp003
import MPP.Solutions.Pnp006
import MPP.Solutions.Pnp008
import MPP.Solutions.Pnp009
import MPP.Solutions.Pnp010
import MPP.Solutions.Pnp011
import MPP.Solutions.Pnp013
import MPP.Solutions.Pnp021
import MPP.Solutions.Pnp025
import MPP.Solutions.Pnp026
import MPP.Solutions.Pnp028
import MPP.Solutions.Pnp030
import MPP.Solutions.Pnp037
import MPP.Solutions.Pnp051
import MPP.Solutions.Pnp081
import MPP.Solutions.Pnp085
import MPP.Solutions.Pnp087
import MPP.Solutions.Pnp090
import MPP.Solutions.Pnp117
import MPP.Solutions.Pnp122
import MPP.Solutions.Pnp127
import MPP.Solutions.Pnp214

namespace MPP.Solutions.Pnp359

open MPP.PvsNP Turing

/-! The step of pnp-357, inlined (its proof uses only merged solutions). -/
namespace Step357



open MPP.PvsNP Turing

/-! The shape test of pnp-362, inlined (its proof uses only merged solutions). -/
namespace Shape362
open MPP.PvsNP Turing

theorem comp_map {f g : List Bool → List Bool}
    (hf : Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f))
    (hg : Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) g)) :
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) (g ∘ f)) := by
  obtain ⟨a⟩ := hf
  obtain ⟨b⟩ := hg
  exact MPP.Solutions.Pnp006.main a b

theorem comp_lang {f : List Bool → List Bool} {L : Lang}
    (hf : Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f))
    (hL : InP L) : InP (fun x => L (f x)) := by
  obtain ⟨a⟩ := hf
  obtain ⟨b⟩ := hL
  exact MPP.Solutions.Pnp006.main a b

theorem shape_iff (w : List Bool) :
    (∃ (k : ℕ) (f1 f2 : Bool), w = List.replicate k false ++ [f1, f2]) ↔
      (2 ≤ w.length ∧ ∀ b ∈ w.reverse.tail.tail, b = false) := by
  constructor
  · rintro ⟨k, f1, f2, rfl⟩
    refine ⟨by simp, fun b hb => ?_⟩
    have h : (List.replicate k false ++ [f1, f2]).reverse.tail.tail = List.replicate k false := by
      simp
    rw [h] at hb
    exact (List.mem_replicate.mp hb).2
  · rintro ⟨hlen, hall⟩
    obtain ⟨u, rfl⟩ : ∃ u, w = u.reverse := ⟨w.reverse, (List.reverse_reverse w).symm⟩
    simp only [List.reverse_reverse, List.length_reverse] at hlen hall
    rcases u with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · have hall' : ∀ x ∈ rest, x = false := by simpa using hall
      have hrev : rest.reverse = List.replicate rest.length false :=
        List.eq_replicate_iff.mpr ⟨by simp, fun x hx => hall' x (List.mem_reverse.mp hx)⟩
      refine ⟨rest.length, b, a, ?_⟩
      simp [List.reverse_cons, hrev]

theorem main : ∃ L : Lang, InP L ∧
    ∀ z : List Bool, L z = true ↔
      ∃ (x : List Bool) (k : ℕ) (f1 f2 : Bool), z = pair x (List.replicate k false ++ [f1, f2]) := by
  obtain ⟨d, hdN, hdx⟩ := MPP.Solutions.Pnp021.main
  obtain ⟨e, heN, hex⟩ := MPP.Solutions.Pnp025.main
  obtain ⟨eqB, hEqB, hEqBx⟩ := MPP.Solutions.Pnp085.main
  obtain ⟨h1, hh1N, hh1⟩ := MPP.Solutions.Pnp026.main d e hdN heN
  obtain ⟨h2, hh2N, hh2⟩ := MPP.Solutions.Pnp026.main id h1 MPP.Solutions.Pnp037.main hh1N
  obtain ⟨C, hC, hCx⟩ := MPP.Solutions.Pnp028.main
  obtain ⟨K, hKN, hKx⟩ := MPP.Solutions.Pnp030.main 2
  obtain ⟨h4, hh4N, hh4⟩ := MPP.Solutions.Pnp026.main id K MPP.Solutions.Pnp037.main hKN
  obtain ⟨T, hTN, hTx⟩ := MPP.Solutions.Pnp117.main
  obtain ⟨r81, hr81N, hr81⟩ := MPP.Solutions.Pnp081.main
  obtain ⟨h3, hh3N, hh3⟩ :=
    MPP.Solutions.Pnp026.main id id MPP.Solutions.Pnp037.main MPP.Solutions.Pnp037.main
  have hrvN := MPP.Solutions.Pnp087.main
  have hA := MPP.Solutions.Pnp122.main
  have hmapN : Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun w : List Bool => e (r81 (h3 (T (T w.reverse)))))) :=
    comp_map (comp_map (comp_map (comp_map (comp_map hrvN hTN) hTN) hh3N) hr81N) heN
  have hmap : ∀ w : List Bool, e (r81 (h3 (T (T w.reverse)))) = (w.reverse.tail.tail).map (fun b => !b) := by
    intro w
    simp [hh3, hr81, hex, hTx]
  have hSA : InP (fun w : List Bool => decide (∀ b ∈ e (r81 (h3 (T (T w.reverse)))), b = true)) :=
    comp_lang hmapN hA
  have hSC : InP (fun w : List Bool => C (h4 w)) := comp_lang hh4N hC
  have hSS : InP (fun w : List Bool => C (h4 w) && decide (∀ b ∈ e (r81 (h3 (T (T w.reverse)))), b = true)) :=
    MPP.Solutions.Pnp011.main _ _ hSC hSA
  have hV : ∀ z : List Bool, eqB (h2 z) = decide (pair (d z) (e z) = z) := by
    intro z
    simp [hh2, hh1, hEqBx]
  have hC' : ∀ w : List Bool, C (h4 w) = true ↔ 2 ≤ w.length := by
    intro w
    rw [hh4 w, hCx, hKx]
    simp
  refine ⟨fun z => eqB (h2 z) && (C (h4 (e z)) && decide (∀ b ∈ e (r81 (h3 (T (T (e z).reverse)))), b = true)),
    MPP.Solutions.Pnp011.main _ _ (comp_lang hh2N hEqB) (comp_lang heN hSS), ?_⟩
  intro z
  have key : (eqB (h2 z) && (C (h4 (e z)) && decide (∀ b ∈ e (r81 (h3 (T (T (e z).reverse)))), b = true))) = true ↔
      (pair (d z) (e z) = z ∧ (2 ≤ (e z).length ∧ ∀ b ∈ (e z).reverse.tail.tail, b = false)) := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, hV, hC', hmap, List.mem_map]
    simp
  rw [key, ← shape_iff]
  constructor
  · rintro ⟨hv, k, f1, f2, hk⟩
    exact ⟨d z, k, f1, f2, by rw [← hk]; exact hv.symm⟩
  · rintro ⟨x, k, f1, f2, rfl⟩
    rw [hdx, hex]
    exact ⟨rfl, k, f1, f2, rfl⟩

end Shape362

namespace Case363

open MPP.PvsNP Computability Turing Turing.TM2.Stmt

/-- Reads a doubled prefix of `w` two symbols at a time. `dec w = (u, r)`: `u` is the list of
bits of the leading equal pairs `[x, x]`, and `r` is what remains after the first unequal pair
(or after the last symbol when fewer than two remain). -/
def dec : List Bool → List Bool × List Bool
  | x :: y :: w => if x = y then (x :: (dec w).1, (dec w).2) else ([], w)
  | _ => ([], [])

/-- The selection: `sel (b :: pair u v) = if b then u else v`. -/
def sel (a : List Bool) : List Bool :=
  if a.headD false = true then (dec a.tail).1 else (dec a.tail).2

/-- Three stacks: `0` input, `1` output, `2` buffer. The state is `(bit, s, t)`: the leading
bit, and two registers holding the last two symbols read. The buffer receives the decoded
bits of `u` in reverse, so popping it into the output writes `u` in order. -/
abbrev machine : FinTM2 where
  K := Fin 3
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := Fin 16
  main := 0
  σ := Bool × Option Bool × Option Bool
  initialState := (false, none, none)
  m := ![
    -- 0: read the leading bit
    pop 0 (fun v o => (o.getD false, v.2.1, v.2.2)) (goto fun _ => 1),
    -- 1, 2: read the next two input symbols
    pop 0 (fun v o => (v.1, o, v.2.2)) (goto fun _ => 2),
    pop 0 (fun v o => (v.1, v.2.1, o)) (goto fun _ => 3),
    -- 3: equal pair: record the bit in the buffer and go on; otherwise the split is found
    branch (fun v => decide (v.2.1 = v.2.2 ∧ v.2.1.isSome = true))
      (push 2 (fun v => v.2.1.getD false) (goto fun _ => 1))
      (goto fun _ => 4),
    -- 4: leading bit true: output the buffer (that is `u`); false: discard it and output `v`
    branch (fun v => v.1) (goto fun _ => 5) (goto fun _ => 9),
    -- 5, 6: move the buffer to the output
    pop 2 (fun v o => (v.1, v.2.1, o)) (goto fun _ => 6),
    branch (fun v => v.2.2.isSome)
      (push 1 (fun v => v.2.2.getD false) (goto fun _ => 5))
      (goto fun _ => 7),
    -- 7, 8: erase the rest of the input
    pop 0 (fun v o => (v.1, v.2.1, o)) (goto fun _ => 8),
    branch (fun v => v.2.2.isSome) (goto fun _ => 7) (goto fun _ => 13),
    -- 9, 10: discard the buffer
    pop 2 (fun v o => (v.1, v.2.1, o)) (goto fun _ => 10),
    branch (fun v => v.2.2.isSome) (goto fun _ => 9) (goto fun _ => 11),
    -- 11, 12: move the rest of the input to the buffer
    pop 0 (fun v o => (v.1, v.2.1, o)) (goto fun _ => 12),
    branch (fun v => v.2.2.isSome)
      (push 2 (fun v => v.2.2.getD false) (goto fun _ => 11))
      (goto fun _ => 14),
    -- 13: reset the state and halt
    load (fun _ => (false, none, none)) halt,
    -- 14, 15: move the buffer to the output, which reverses it back into input order
    pop 2 (fun v o => (v.1, v.2.1, o)) (goto fun _ => 15),
    branch (fun v => v.2.2.isSome)
      (push 1 (fun v => v.2.2.getD false) (goto fun _ => 14))
      (goto fun _ => 13)]

/-- Configuration with label `l`, state `st`, input stack `i`, output stack `o`, buffer `c`. -/
def cfg (l : Fin 16) (st : Bool × Option Bool × Option Bool) (i o c : List Bool) : machine.Cfg :=
  ⟨some l, st, ![i, o, c]⟩

/-- `c` reaches `c'` in exactly `k` steps. -/
def Rch (c c' : machine.Cfg) (k : ℕ) : Prop :=
  (flip bind machine.step)^[k] (some c) = some c'

theorem upd0 {α : Type} (a b c x : List α) : Function.update ![a, b, c] 0 x = ![x, b, c] := by
  funext k; fin_cases k <;> simp [Function.update]

theorem upd1 {α : Type} (a b c x : List α) : Function.update ![a, b, c] 1 x = ![a, x, c] := by
  funext k; fin_cases k <;> simp [Function.update]

theorem upd2 {α : Type} (a b c x : List α) : Function.update ![a, b, c] 2 x = ![a, b, x] := by
  funext k; fin_cases k <;> simp [Function.update]

theorem rch_one {c c' : machine.Cfg} (h : machine.step c = some c') : Rch c c' 1 := by
  unfold Rch
  rw [Function.iterate_one]
  exact h

theorem rch_trans {c c' c'' : machine.Cfg} {k₁ k₂ : ℕ} (h₁ : Rch c c' k₁) (h₂ : Rch c' c'' k₂) :
    Rch c c'' (k₁ + k₂) := by
  unfold Rch at *
  rw [add_comm, Function.iterate_add_apply, h₁, h₂]

theorem step0 (st : Bool × Option Bool × Option Bool) (i o c : List Bool) :
    machine.step (cfg 0 st i o c) = some (cfg 1 (i.headD false, st.2.1, st.2.2) i.tail o c) := by
  cases i <;> simp [FinTM2.step, cfg, machine, TM2.step, TM2.stepAux, upd0, upd1, upd2] <;> rfl

theorem step1 (st : Bool × Option Bool × Option Bool) (i o c : List Bool) :
    machine.step (cfg 1 st i o c) = some (cfg 2 (st.1, i.head?, st.2.2) i.tail o c) := by
  cases i <;> simp [FinTM2.step, cfg, machine, TM2.step, TM2.stepAux, upd0, upd1, upd2] <;> rfl

theorem step2 (st : Bool × Option Bool × Option Bool) (i o c : List Bool) :
    machine.step (cfg 2 st i o c) = some (cfg 3 (st.1, st.2.1, i.head?) i.tail o c) := by
  cases i <;> simp [FinTM2.step, cfg, machine, TM2.step, TM2.stepAux, upd0, upd1, upd2] <;> rfl

theorem step3_eq (st : Bool × Option Bool × Option Bool) (i o c : List Bool)
    (h : st.2.1 = st.2.2 ∧ st.2.1.isSome = true) :
    machine.step (cfg 3 st i o c) = some (cfg 1 st i o (st.2.1.getD false :: c)) := by
  have hc : (decide (st.2.1 = st.2.2) && st.2.1.isSome) = true := by
    rw [h.2, decide_eq_true h.1]; rfl
  simp [FinTM2.step, cfg, machine, TM2.step, TM2.stepAux, hc, upd2] <;> rfl

theorem step3_ne (st : Bool × Option Bool × Option Bool) (i o c : List Bool)
    (h : ¬ (st.2.1 = st.2.2 ∧ st.2.1.isSome = true)) :
    machine.step (cfg 3 st i o c) = some (cfg 4 st i o c) := by
  have hc : (decide (st.2.1 = st.2.2) && st.2.1.isSome) = false := by
    by_contra hne
    simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hne
    exact h hne
  simp [FinTM2.step, cfg, machine, TM2.step, TM2.stepAux, hc] <;> rfl

theorem step4_t (st : Bool × Option Bool × Option Bool) (i o c : List Bool) (h : st.1 = true) :
    machine.step (cfg 4 st i o c) = some (cfg 5 st i o c) := by
  simp [FinTM2.step, cfg, machine, TM2.step, TM2.stepAux, h] <;> rfl

theorem step4_f (st : Bool × Option Bool × Option Bool) (i o c : List Bool) (h : st.1 = false) :
    machine.step (cfg 4 st i o c) = some (cfg 9 st i o c) := by
  simp [FinTM2.step, cfg, machine, TM2.step, TM2.stepAux, h] <;> rfl

theorem step5 (st : Bool × Option Bool × Option Bool) (i o c : List Bool) :
    machine.step (cfg 5 st i o c) = some (cfg 6 (st.1, st.2.1, c.head?) i o c.tail) := by
  cases c <;> simp [FinTM2.step, cfg, machine, TM2.step, TM2.stepAux, upd2] <;> rfl

theorem step6_some (st : Bool × Option Bool × Option Bool) (i o c : List Bool) (y : Bool)
    (h : st.2.2 = some y) :
    machine.step (cfg 6 st i o c) = some (cfg 5 st i (y :: o) c) := by
  simp [FinTM2.step, cfg, machine, TM2.step, TM2.stepAux, h, upd1] <;> rfl

theorem step6_none (st : Bool × Option Bool × Option Bool) (i o c : List Bool)
    (h : st.2.2 = none) :
    machine.step (cfg 6 st i o c) = some (cfg 7 st i o c) := by
  simp [FinTM2.step, cfg, machine, TM2.step, TM2.stepAux, h] <;> rfl

theorem step7 (st : Bool × Option Bool × Option Bool) (i o c : List Bool) :
    machine.step (cfg 7 st i o c) = some (cfg 8 (st.1, st.2.1, i.head?) i.tail o c) := by
  cases i <;> simp [FinTM2.step, cfg, machine, TM2.step, TM2.stepAux, upd0] <;> rfl

theorem step8_some (st : Bool × Option Bool × Option Bool) (i o c : List Bool) (y : Bool)
    (h : st.2.2 = some y) :
    machine.step (cfg 8 st i o c) = some (cfg 7 st i o c) := by
  simp [FinTM2.step, cfg, machine, TM2.step, TM2.stepAux, h] <;> rfl

theorem step8_none (st : Bool × Option Bool × Option Bool) (i o c : List Bool)
    (h : st.2.2 = none) :
    machine.step (cfg 8 st i o c) = some (cfg 13 st i o c) := by
  simp [FinTM2.step, cfg, machine, TM2.step, TM2.stepAux, h] <;> rfl

theorem step9 (st : Bool × Option Bool × Option Bool) (i o c : List Bool) :
    machine.step (cfg 9 st i o c) = some (cfg 10 (st.1, st.2.1, c.head?) i o c.tail) := by
  cases c <;> simp [FinTM2.step, cfg, machine, TM2.step, TM2.stepAux, upd2] <;> rfl

theorem step10_some (st : Bool × Option Bool × Option Bool) (i o c : List Bool) (y : Bool)
    (h : st.2.2 = some y) :
    machine.step (cfg 10 st i o c) = some (cfg 9 st i o c) := by
  simp [FinTM2.step, cfg, machine, TM2.step, TM2.stepAux, h] <;> rfl

theorem step10_none (st : Bool × Option Bool × Option Bool) (i o c : List Bool)
    (h : st.2.2 = none) :
    machine.step (cfg 10 st i o c) = some (cfg 11 st i o c) := by
  simp [FinTM2.step, cfg, machine, TM2.step, TM2.stepAux, h] <;> rfl

theorem step11 (st : Bool × Option Bool × Option Bool) (i o c : List Bool) :
    machine.step (cfg 11 st i o c) = some (cfg 12 (st.1, st.2.1, i.head?) i.tail o c) := by
  cases i <;> simp [FinTM2.step, cfg, machine, TM2.step, TM2.stepAux, upd0] <;> rfl

theorem step12_some (st : Bool × Option Bool × Option Bool) (i o c : List Bool) (y : Bool)
    (h : st.2.2 = some y) :
    machine.step (cfg 12 st i o c) = some (cfg 11 st i o (y :: c)) := by
  simp [FinTM2.step, cfg, machine, TM2.step, TM2.stepAux, h, upd2] <;> rfl

theorem step12_none (st : Bool × Option Bool × Option Bool) (i o c : List Bool)
    (h : st.2.2 = none) :
    machine.step (cfg 12 st i o c) = some (cfg 14 st i o c) := by
  simp [FinTM2.step, cfg, machine, TM2.step, TM2.stepAux, h] <;> rfl

theorem step13 (st : Bool × Option Bool × Option Bool) (i o c : List Bool) :
    machine.step (cfg 13 st i o c) = some ⟨none, (false, none, none), ![i, o, c]⟩ := by
  simp [FinTM2.step, cfg, machine, TM2.step, TM2.stepAux] <;> rfl

theorem step14 (st : Bool × Option Bool × Option Bool) (i o c : List Bool) :
    machine.step (cfg 14 st i o c) = some (cfg 15 (st.1, st.2.1, c.head?) i o c.tail) := by
  cases c <;> simp [FinTM2.step, cfg, machine, TM2.step, TM2.stepAux, upd2] <;> rfl

theorem step15_some (st : Bool × Option Bool × Option Bool) (i o c : List Bool) (y : Bool)
    (h : st.2.2 = some y) :
    machine.step (cfg 15 st i o c) = some (cfg 14 st i (y :: o) c) := by
  simp [FinTM2.step, cfg, machine, TM2.step, TM2.stepAux, h, upd1] <;> rfl

theorem step15_none (st : Bool × Option Bool × Option Bool) (i o c : List Bool)
    (h : st.2.2 = none) :
    machine.step (cfg 15 st i o c) = some (cfg 13 st i o c) := by
  simp [FinTM2.step, cfg, machine, TM2.step, TM2.stepAux, h] <;> rfl

/-! Loops. Each loop pops until its stack is empty; a step through a loop body is two steps. -/

theorem flushU : ∀ (c : List Bool) (st : Bool × Option Bool × Option Bool) (i o : List Bool),
    Rch (cfg 5 st i o c) (cfg 7 (st.1, st.2.1, none) i (c.reverse ++ o) []) (2 * c.length + 2)
  | [], st, i, o => by
    have h1 : Rch (cfg 5 st i o []) (cfg 6 (st.1, st.2.1, none) i o []) 1 :=
      rch_one (by rw [step5]; rfl)
    have h2 : Rch (cfg 6 (st.1, st.2.1, none) i o []) (cfg 7 (st.1, st.2.1, none) i o []) 1 :=
      rch_one (step6_none _ _ _ _ rfl)
    simpa using rch_trans h1 h2
  | y :: c, st, i, o => by
    have h1 : Rch (cfg 5 st i o (y :: c)) (cfg 6 (st.1, st.2.1, some y) i o c) 1 :=
      rch_one (by rw [step5]; rfl)
    have h2 : Rch (cfg 6 (st.1, st.2.1, some y) i o c) (cfg 5 (st.1, st.2.1, some y) i (y :: o) c) 1 :=
      rch_one (step6_some _ _ _ _ y rfl)
    have h3 := flushU c (st.1, st.2.1, some y) i (y :: o)
    have h := rch_trans h1 (rch_trans h2 h3)
    have e : c.reverse ++ (y :: o) = (y :: c).reverse ++ o := by simp
    have k : 1 + (1 + (2 * c.length + 2)) = 2 * (y :: c).length + 2 := by simp; omega
    rw [e, k] at h
    exact h

theorem flushV : ∀ (c : List Bool) (st : Bool × Option Bool × Option Bool) (i o : List Bool),
    Rch (cfg 14 st i o c) (cfg 13 (st.1, st.2.1, none) i (c.reverse ++ o) []) (2 * c.length + 2)
  | [], st, i, o => by
    have h1 : Rch (cfg 14 st i o []) (cfg 15 (st.1, st.2.1, none) i o []) 1 :=
      rch_one (by rw [step14]; rfl)
    have h2 : Rch (cfg 15 (st.1, st.2.1, none) i o []) (cfg 13 (st.1, st.2.1, none) i o []) 1 :=
      rch_one (step15_none _ _ _ _ rfl)
    simpa using rch_trans h1 h2
  | y :: c, st, i, o => by
    have h1 : Rch (cfg 14 st i o (y :: c)) (cfg 15 (st.1, st.2.1, some y) i o c) 1 :=
      rch_one (by rw [step14]; rfl)
    have h2 : Rch (cfg 15 (st.1, st.2.1, some y) i o c) (cfg 14 (st.1, st.2.1, some y) i (y :: o) c) 1 :=
      rch_one (step15_some _ _ _ _ y rfl)
    have h3 := flushV c (st.1, st.2.1, some y) i (y :: o)
    have h := rch_trans h1 (rch_trans h2 h3)
    have e : c.reverse ++ (y :: o) = (y :: c).reverse ++ o := by simp
    have k : 1 + (1 + (2 * c.length + 2)) = 2 * (y :: c).length + 2 := by simp; omega
    rw [e, k] at h
    exact h

theorem dropV : ∀ (i : List Bool) (st : Bool × Option Bool × Option Bool) (o : List Bool),
    Rch (cfg 7 st i o []) (cfg 13 (st.1, st.2.1, none) [] o []) (2 * i.length + 2)
  | [], st, o => by
    have h1 : Rch (cfg 7 st [] o []) (cfg 8 (st.1, st.2.1, none) [] o []) 1 :=
      rch_one (by rw [step7]; rfl)
    have h2 : Rch (cfg 8 (st.1, st.2.1, none) [] o []) (cfg 13 (st.1, st.2.1, none) [] o []) 1 :=
      rch_one (step8_none _ _ _ _ rfl)
    simpa using rch_trans h1 h2
  | y :: i, st, o => by
    have h1 : Rch (cfg 7 st (y :: i) o []) (cfg 8 (st.1, st.2.1, some y) i o []) 1 :=
      rch_one (by rw [step7]; rfl)
    have h2 : Rch (cfg 8 (st.1, st.2.1, some y) i o []) (cfg 7 (st.1, st.2.1, some y) i o []) 1 :=
      rch_one (step8_some _ _ _ _ y rfl)
    have h3 := dropV i (st.1, st.2.1, some y) o
    have h := rch_trans h1 (rch_trans h2 h3)
    have k : 1 + (1 + (2 * i.length + 2)) = 2 * (y :: i).length + 2 := by simp; omega
    rw [k] at h
    exact h

theorem skipU : ∀ (c : List Bool) (st : Bool × Option Bool × Option Bool) (i o : List Bool),
    Rch (cfg 9 st i o c) (cfg 11 (st.1, st.2.1, none) i o []) (2 * c.length + 2)
  | [], st, i, o => by
    have h1 : Rch (cfg 9 st i o []) (cfg 10 (st.1, st.2.1, none) i o []) 1 :=
      rch_one (by rw [step9]; rfl)
    have h2 : Rch (cfg 10 (st.1, st.2.1, none) i o []) (cfg 11 (st.1, st.2.1, none) i o []) 1 :=
      rch_one (step10_none _ _ _ _ rfl)
    simpa using rch_trans h1 h2
  | y :: c, st, i, o => by
    have h1 : Rch (cfg 9 st i o (y :: c)) (cfg 10 (st.1, st.2.1, some y) i o c) 1 :=
      rch_one (by rw [step9]; rfl)
    have h2 : Rch (cfg 10 (st.1, st.2.1, some y) i o c) (cfg 9 (st.1, st.2.1, some y) i o c) 1 :=
      rch_one (step10_some _ _ _ _ y rfl)
    have h3 := skipU c (st.1, st.2.1, some y) i o
    have h := rch_trans h1 (rch_trans h2 h3)
    have k : 1 + (1 + (2 * c.length + 2)) = 2 * (y :: c).length + 2 := by simp; omega
    rw [k] at h
    exact h

theorem copyV : ∀ (i : List Bool) (st : Bool × Option Bool × Option Bool) (o c : List Bool),
    Rch (cfg 11 st i o c) (cfg 14 (st.1, st.2.1, none) [] o (i.reverse ++ c)) (2 * i.length + 2)
  | [], st, o, c => by
    have h1 : Rch (cfg 11 st [] o c) (cfg 12 (st.1, st.2.1, none) [] o c) 1 :=
      rch_one (by rw [step11]; rfl)
    have h2 : Rch (cfg 12 (st.1, st.2.1, none) [] o c) (cfg 14 (st.1, st.2.1, none) [] o c) 1 :=
      rch_one (step12_none _ _ _ _ rfl)
    simpa using rch_trans h1 h2
  | y :: i, st, o, c => by
    have h1 : Rch (cfg 11 st (y :: i) o c) (cfg 12 (st.1, st.2.1, some y) i o c) 1 :=
      rch_one (by rw [step11]; rfl)
    have h2 : Rch (cfg 12 (st.1, st.2.1, some y) i o c) (cfg 11 (st.1, st.2.1, some y) i o (y :: c)) 1 :=
      rch_one (step12_some _ _ _ _ y rfl)
    have h3 := copyV i (st.1, st.2.1, some y) o (y :: c)
    have h := rch_trans h1 (rch_trans h2 h3)
    have k : 1 + (1 + (2 * i.length + 2)) = 2 * (y :: i).length + 2 := by simp; omega
    have e : i.reverse ++ (y :: c) = (y :: i).reverse ++ c := by simp
    rw [k, e] at h
    exact h

/-- Decoding: from label `1` the machine reads pairs until an unequal pair or the end, pushing
the equal bits onto the buffer, and reaches label `4` with the rest of the input. -/
theorem decode : ∀ (w : List Bool) (r : Bool) (s t : Option Bool) (o c : List Bool),
    ∃ s' t', Rch (cfg 1 (r, s, t) w o c) (cfg 4 (r, s', t') (dec w).2 o ((dec w).1.reverse ++ c))
      (3 * ((dec w).1.length + 1))
  | [], r, s, t, o, c => by
    have h1 : Rch (cfg 1 (r, s, t) [] o c) (cfg 2 (r, none, t) [] o c) 1 :=
      rch_one (by rw [step1]; rfl)
    have h2 : Rch (cfg 2 (r, none, t) [] o c) (cfg 3 (r, none, none) [] o c) 1 :=
      rch_one (by rw [step2]; rfl)
    have h3 : Rch (cfg 3 (r, none, none) [] o c) (cfg 4 (r, none, none) [] o c) 1 :=
      rch_one (step3_ne _ _ _ _ (by simp))
    refine ⟨none, none, ?_⟩
    simpa [dec] using rch_trans h1 (rch_trans h2 h3)
  | [x], r, s, t, o, c => by
    have h1 : Rch (cfg 1 (r, s, t) [x] o c) (cfg 2 (r, some x, t) [] o c) 1 :=
      rch_one (by rw [step1]; rfl)
    have h2 : Rch (cfg 2 (r, some x, t) [] o c) (cfg 3 (r, some x, none) [] o c) 1 :=
      rch_one (by rw [step2]; rfl)
    have h3 : Rch (cfg 3 (r, some x, none) [] o c) (cfg 4 (r, some x, none) [] o c) 1 :=
      rch_one (step3_ne _ _ _ _ (by simp))
    refine ⟨some x, none, ?_⟩
    simpa [dec] using rch_trans h1 (rch_trans h2 h3)
  | x :: y :: w, r, s, t, o, c => by
    by_cases hxy : x = y
    · have h1 : Rch (cfg 1 (r, s, t) (x :: y :: w) o c) (cfg 2 (r, some x, t) (y :: w) o c) 1 :=
        rch_one (by rw [step1]; rfl)
      have h2 : Rch (cfg 2 (r, some x, t) (y :: w) o c) (cfg 3 (r, some x, some y) w o c) 1 :=
        rch_one (by rw [step2]; rfl)
      have h3 : Rch (cfg 3 (r, some x, some y) w o c) (cfg 1 (r, some x, some y) w o (x :: c)) 1 :=
        rch_one (step3_eq _ _ _ _ (by simp [hxy]))
      obtain ⟨s', t', hr⟩ := decode w r (some x) (some y) o (x :: c)
      refine ⟨s', t', ?_⟩
      have hd : dec (x :: y :: w) = (x :: (dec w).1, (dec w).2) := by simp [dec, hxy]
      rw [hd]
      have e1 : ((x :: (dec w).1).reverse ++ c) = (dec w).1.reverse ++ (x :: c) := by simp
      have e2 : 3 * ((x :: (dec w).1).length + 1) = 1 + (1 + (1 + 3 * ((dec w).1.length + 1))) := by
        simp; ring
      rw [e1, e2]
      exact rch_trans h1 (rch_trans h2 (rch_trans h3 hr))
    · have h1 : Rch (cfg 1 (r, s, t) (x :: y :: w) o c) (cfg 2 (r, some x, t) (y :: w) o c) 1 :=
        rch_one (by rw [step1]; rfl)
      have h2 : Rch (cfg 2 (r, some x, t) (y :: w) o c) (cfg 3 (r, some x, some y) w o c) 1 :=
        rch_one (by rw [step2]; rfl)
      have h3 : Rch (cfg 3 (r, some x, some y) w o c) (cfg 4 (r, some x, some y) w o c) 1 :=
        rch_one (step3_ne _ _ _ _ (by simp [hxy]))
      refine ⟨some x, some y, ?_⟩
      have hd : dec (x :: y :: w) = ([], w) := by simp [dec, hxy]
      rw [hd]
      simpa using rch_trans h1 (rch_trans h2 h3)

/-- The decoder reads at most the input length. -/
theorem dec_bound : ∀ w : List Bool, 2 * (dec w).1.length + (dec w).2.length ≤ w.length
  | [] => by simp [dec]
  | [x] => by simp [dec]
  | x :: y :: w => by
    by_cases hxy : x = y
    · have := dec_bound w
      simp [dec, hxy]
      omega
    · simp [dec, hxy]
      omega

theorem dec_pair : ∀ (u v : List Bool), dec (u.flatMap (fun b => [b, b]) ++ [false, true] ++ v) = (u, v)
  | [], v => by simp [dec]
  | x :: u, v => by
    have ih := dec_pair u v
    have e : (x :: u).flatMap (fun b => [b, b]) ++ [false, true] ++ v
        = x :: x :: (u.flatMap (fun b => [b, b]) ++ [false, true] ++ v) := by simp
    rw [e, dec, if_pos rfl, ih]

theorem sel_pair (b : Bool) (u v : List Bool) : sel (b :: pair u v) = if b = true then u else v := by
  have h := dec_pair u v
  unfold sel pair
  simp only [List.headD_cons, List.tail_cons]
  rw [h]

theorem initList_eq (a : List Bool) : initList machine a = cfg 0 (false, none, none) a [] [] := by
  simp [initList, cfg, machine]
  congr 1
  funext k
  fin_cases k <;> simp

theorem haltList_eq (o : List Bool) :
    haltList machine o = ⟨none, (false, none, none), ![[], o, []]⟩ := by
  simp [haltList, machine]
  congr 1
  funext k
  fin_cases k <;> simp

/-- The machine run on `a`: it halts with output `sel a`, in at most `4 |a| + 16` steps. -/
theorem rch_cast {c c' : machine.Cfg} {k k' : ℕ} (h : Rch c c' k) (e : k = k') : Rch c c' k' := by
  subst e
  exact h

/-- The number of steps of the run on `a`. -/
def kOf (a : List Bool) : ℕ :=
  if a.headD false = true then 5 * (dec a.tail).1.length + 2 * (dec a.tail).2.length + 10
  else 5 * (dec a.tail).1.length + 4 * (dec a.tail).2.length + 12

theorem run (a : List Bool) :
    Rch (cfg 0 (false, none, none) a [] []) ⟨none, (false, none, none), ![[], sel a, []]⟩ (kOf a) ∧
      kOf a ≤ 4 * a.length + 16 := by
  have h0 : Rch (cfg 0 (false, none, none) a [] []) (cfg 1 (a.headD false, none, none) a.tail [] []) 1 :=
    rch_one (by rw [step0])
  obtain ⟨s', t', hd⟩ := decode a.tail (a.headD false) none none [] []
  have hb := dec_bound a.tail
  have hlen : a.tail.length ≤ a.length := by cases a <;> simp
  simp only [List.append_nil] at hd
  by_cases hbit : a.headD false = true
  · have hs : sel a = (dec a.tail).1 := by unfold sel; rw [if_pos hbit]
    rw [hbit] at h0 hd
    have h4 : Rch (cfg 4 (true, s', t') (dec a.tail).2 [] (dec a.tail).1.reverse)
        (cfg 5 (true, s', t') (dec a.tail).2 [] (dec a.tail).1.reverse) 1 :=
      rch_one (step4_t _ _ _ _ rfl)
    have hf := flushU (dec a.tail).1.reverse (true, s', t') (dec a.tail).2 []
    have hd7 := dropV (dec a.tail).2 (true, s', none) ((dec a.tail).1.reverse.reverse ++ [])
    have hfin := rch_trans h0 (rch_trans hd (rch_trans h4 (rch_trans hf
      (rch_trans hd7 (rch_one (step13 _ _ _ _))))))
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hfin
    rw [hs]
    refine ⟨rch_cast hfin (by unfold kOf; rw [if_pos hbit]; omega), ?_⟩
    unfold kOf
    split <;> omega
  · have hbf : a.headD false = false := by simpa using hbit
    have hs : sel a = (dec a.tail).2 := by
      unfold sel
      rw [if_neg (by rw [hbf]; exact Bool.false_ne_true)]
    rw [hbf] at h0 hd
    have h4 : Rch (cfg 4 (false, s', t') (dec a.tail).2 [] (dec a.tail).1.reverse)
        (cfg 9 (false, s', t') (dec a.tail).2 [] (dec a.tail).1.reverse) 1 :=
      rch_one (step4_f _ _ _ _ rfl)
    have hs9 := skipU (dec a.tail).1.reverse (false, s', t') (dec a.tail).2 []
    have hc := copyV (dec a.tail).2 (false, s', none) [] []
    have hf2 := flushV ((dec a.tail).2.reverse ++ []) (false, s', none) [] []
    have hfin := rch_trans h0 (rch_trans hd (rch_trans h4 (rch_trans hs9 (rch_trans hc
      (rch_trans hf2 (rch_one (step13 _ _ _ _)))))))
    simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at hfin
    rw [hs]
    refine ⟨rch_cast hfin (by unfold kOf; rw [if_neg hbit]; omega), ?_⟩
    unfold kOf
    split <;> omega

theorem sel_main : ∃ sel : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) sel) ∧
      ∀ (b : Bool) (u v : List Bool), sel (b :: pair u v) = if b = true then u else v := by
  refine ⟨sel, ⟨?_⟩, fun b u v => sel_pair b u v⟩
  refine { tm := machine
           inputAlphabet := Equiv.refl Bool
           outputAlphabet := Equiv.refl Bool
           time := 4 * Polynomial.X + 16
           outputsFun := ?_ }
  intro a
  obtain ⟨hk, hle⟩ := run a
  refine ⟨⟨kOf a, ?_⟩, ?_⟩
  · show (flip bind machine.step)^[kOf a] (some (initList machine (List.map (Equiv.refl Bool).invFun (id a)))) =
      Option.map (haltList machine) (some (List.map (Equiv.refl Bool).invFun (id (sel a))))
    have h : List.map (Equiv.refl Bool).invFun (id a) = a := by simp
    have h2 : List.map (Equiv.refl Bool).invFun (id (sel a)) = sel a := by simp
    simp only [h, h2]
    rw [initList_eq]
    change _ = some (haltList machine (sel a))
    rw [haltList_eq]
    exact hk
  · simpa using hle

/-- The decision bit of a polynomial-time language, written as a one-symbol list, is a
polynomial-time map: a machine for `p` (output `encodeBool`) is a machine for `z ↦ [p z]`
(`encodeBool b = [b]`). Concatenating it with `f` (pnp-127) gives `p z :: f z`. -/
theorem prefix_main : ∀ (p : Lang) (f : List Bool → List Bool), InP p →
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f) →
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun z => p z :: f z)) := by
  intro p f hp hf
  unfold InP at hp
  obtain ⟨M⟩ := hp
  have hq : Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) (fun z => [p z])) :=
    ⟨{ toTM2ComputableAux := M.toTM2ComputableAux
       time := M.time
       outputsFun := fun a => M.outputsFun a }⟩
  obtain ⟨h, ⟨hh⟩, heq⟩ := MPP.Solutions.Pnp127.main (fun z => [p z]) f hq hf
  have hfun : (fun z => p z :: f z) = h :=
    funext fun z => (rfl : p z :: f z = [p z] ++ f z).trans (heq z).symm
  rw [hfun]
  exact ⟨hh⟩

/-- The case combinator: the output is `f z` when the decision `p z` holds and `g z` otherwise.
It is the composition of pnp-026 (the pair `pair (f z) (g z)`), pnp-365 (the decision bit in front
of it) and the selection of pnp-364, by pnp-006. -/
theorem main : ∀ (p : Lang) (f g : List Bool → List Bool), InP p →
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f) →
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) g) →
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun z => if p z = true then f z else g z)) := by
  intro p f g hp hf hg
  obtain ⟨h, ⟨hh⟩, hpair⟩ := MPP.Solutions.Pnp026.main f g hf hg
  obtain ⟨hk⟩ := prefix_main p h hp ⟨hh⟩
  obtain ⟨sel, ⟨hs⟩, hsel⟩ := sel_main
  have hfun : (fun z => if p z = true then f z else g z) = sel ∘ (fun z => p z :: h z) := by
    funext z
    simp only [Function.comp_apply, hpair]
    exact (hsel _ _ _).symm
  rw [hfun]
  exact MPP.Solutions.Pnp006.main hk hs

end Case363


/-! Glue for the pnp-357 step, using only merged solutions and the inlined pnp-362 and pnp-363. -/

/-- Two Boolean maps as one list `[L z, M z]`: the machine of pnp-009 with its output read as a list. -/
theorem bits2 (L M : Lang) (hL : InP L) (hM : InP M) :
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun z => [L z, M z])) := by
  obtain ⟨h⟩ := MPP.Solutions.Pnp009.main L M hL hM
  exact ⟨h.toTM2ComputableAux, h.time, fun a => h.outputsFun a⟩

theorem inP_const (c : Bool) : InP (fun _ : List Bool => c) := by
  cases c
  · obtain ⟨g, ⟨hg⟩, hgx⟩ := MPP.Solutions.Pnp030.main 0
    have h := MPP.Solutions.Pnp008.main (fun x : List Bool => x.headD false) g
      MPP.Solutions.Pnp013.main hg
    simpa [hgx] using h
  · exact MPP.Solutions.Pnp003.main

theorem list_const (a b : Bool) :
    ∃ g : List Bool → List Bool, Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) g) ∧ ∀ x, g x = [a, b] :=
  ⟨fun _ => [a, b], bits2 (fun _ => a) (fun _ => b) (inP_const a) (inP_const b), fun _ => rfl⟩

theorem rev_map : ∃ R : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) R) ∧
    ∀ w : List Bool, R w = w.reverse := by
  obtain ⟨e, he, hex⟩ := MPP.Solutions.Pnp025.main
  exact ⟨fun w => e (pair w w.reverse), Shape362.comp_map MPP.Solutions.Pnp090.main he,
    fun w => hex w w.reverse⟩

theorem gcell (G : List Bool → List Bool)
    (hG : Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) G))
    (d : List Bool → List Bool)
    (hd : Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) d))
    (P : List Bool → List Bool)
    (hP : Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) P))
    (a b : Bool) :
    ∃ g : Lang, InP g ∧ ∀ z, g z = (G (pair (d z) (P z ++ [a, b]))).headD false := by
  obtain ⟨C, hC, hCx⟩ := list_const a b
  obtain ⟨Q, hQ, hQx⟩ := MPP.Solutions.Pnp127.main P C hP hC
  obtain ⟨M, hM, hMx⟩ := MPP.Solutions.Pnp026.main d Q hd hQ
  have hGM := Shape362.comp_map hM hG
  refine ⟨fun z => (G (M z)).headD false, ?_, fun z => ?_⟩
  · exact Shape362.comp_lang hGM MPP.Solutions.Pnp013.main
  · simp only [hMx, hQx, hCx]

theorem flat_length (x : List Bool) : (x.flatMap fun b => [b, b]).length = 2 * x.length := by
  induction x with
  | nil => rfl
  | cons a x ih => simp [List.flatMap_cons, ih]; omega

theorem pair_length (x w : List Bool) : (pair x w).length = 2 * x.length + 2 + w.length := by
  simp [pair, flat_length]
  omega

theorem main : ∀ G : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) G) →
    ∃ S : List Bool → List Bool,
      Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) S) ∧
      (∀ z : List Bool, (S z).length ≤ z.length + 1) ∧
      ∀ (x : List Bool) (k : ℕ) (f1 f2 : Bool),
        S (pair x (List.replicate k false ++ [f1, f2])) =
          pair x (List.replicate (k + 1) false ++ [
            (f1 && (G (pair x (List.replicate k false ++ [false, false]))).headD false) ||
              (f2 && (G (pair x (List.replicate k false ++ [true, false]))).headD false),
            (f1 && (G (pair x (List.replicate k false ++ [false, true]))).headD false) ||
              (f2 && (G (pair x (List.replicate k false ++ [true, true]))).headD false)]) := by
  intro G hG
  obtain ⟨d, hd, hdx⟩ := MPP.Solutions.Pnp021.main
  obtain ⟨e, he, hex⟩ := MPP.Solutions.Pnp025.main
  obtain ⟨R, hR, hRx⟩ := rev_map
  obtain ⟨T, hT, hTx⟩ := MPP.Solutions.Pnp117.main
  obtain ⟨c1, ⟨hc1⟩, hc1x⟩ := MPP.Solutions.Pnp030.main 1
  have hP : Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun z => R (T (T (R (e z)))))) :=
    Shape362.comp_map (Shape362.comp_map (Shape362.comp_map (Shape362.comp_map he hR) hT) hT) hR
  have hF1 : InP (fun z => (T (R (e z))).headD false) :=
    Shape362.comp_lang (Shape362.comp_map (Shape362.comp_map he hR) hT) MPP.Solutions.Pnp013.main
  have hF2 : InP (fun z => (R (e z)).headD false) :=
    Shape362.comp_lang (Shape362.comp_map he hR) MPP.Solutions.Pnp013.main
  obtain ⟨g00, hg00, hg00x⟩ := gcell G hG d hd _ hP false false
  obtain ⟨g10, hg10, hg10x⟩ := gcell G hG d hd _ hP true false
  obtain ⟨g01, hg01, hg01x⟩ := gcell G hG d hd _ hP false true
  obtain ⟨g11, hg11, hg11x⟩ := gcell G hG d hd _ hP true true
  obtain ⟨o1, ho1, ho1x⟩ : ∃ o : Lang, InP o ∧ ∀ z, o z =
      (((T (R (e z))).headD false && g00 z) || ((R (e z)).headD false && g10 z)) :=
    ⟨_, MPP.Solutions.Pnp010.main _ _ (MPP.Solutions.Pnp011.main _ _ hF1 hg00)
      (MPP.Solutions.Pnp011.main _ _ hF2 hg10), fun z => rfl⟩
  obtain ⟨o2, ho2, ho2x⟩ : ∃ o : Lang, InP o ∧ ∀ z, o z =
      (((T (R (e z))).headD false && g01 z) || ((R (e z)).headD false && g11 z)) :=
    ⟨_, MPP.Solutions.Pnp010.main _ _ (MPP.Solutions.Pnp011.main _ _ hF1 hg01)
      (MPP.Solutions.Pnp011.main _ _ hF2 hg11), fun z => rfl⟩
  have hO : Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun z => [o1 z, o2 z])) := bits2 o1 o2 ho1 ho2
  obtain ⟨Q, hQ, hQx⟩ := MPP.Solutions.Pnp127.main c1 (fun z => [o1 z, o2 z]) ⟨hc1⟩ hO
  obtain ⟨H, hH, hHx⟩ := MPP.Solutions.Pnp127.main (fun z => R (T (T (R (e z))))) Q hP hQ
  obtain ⟨FF, hFF, hFFx⟩ := MPP.Solutions.Pnp026.main d H hd hH
  obtain ⟨SL, hSL, hSLx⟩ := Shape362.main
  have hcase := Case363.main SL FF id hSL hFF MPP.Solutions.Pnp037.main
  have hPz : ∀ (x : List Bool) (k : ℕ) (f1 f2 : Bool),
      R (T (T (R (e (pair x (List.replicate k false ++ [f1, f2])))))) = List.replicate k false := by
    intro x k f1 f2
    simp only [hex, hRx, hTx]
    simp
  refine ⟨fun z => if SL z = true then FF z else id z, hcase, ?_, ?_⟩
  · intro z
    by_cases hz : SL z = true
    · obtain ⟨x, k, f1, f2, rfl⟩ := (hSLx _).mp hz
      simp only [if_pos hz, hFFx, hdx, hHx, hQx, hc1x, hPz, pair_length]
      simp
      omega
    · simp [hz]
  · intro x k f1 f2
    have hz : SL (pair x (List.replicate k false ++ [f1, f2])) = true :=
      (hSLx _).mpr ⟨x, k, f1, f2, rfl⟩
    simp only [if_pos hz, hFFx, hdx, hHx, hQx, hc1x, ho1x, ho2x, hg00x, hg10x, hg01x, hg11x,
      hex, hRx, hTx]
    simp [List.replicate_succ', List.append_assoc]

end Step357

namespace Step358



open MPP.PvsNP

theorem main : ∀ (R : ℕ → Bool → Bool → Bool) (x : List Bool) (S : List Bool → List Bool),
    (∀ (k : ℕ) (f1 f2 : Bool),
      S (pair x (List.replicate k false ++ [f1, f2])) =
        pair x (List.replicate (k + 1) false ++ [
          (f1 && R k false false) || (f2 && R k true false),
          (f1 && R k false true) || (f2 && R k true true)])) →
    ∀ n : ℕ, S^[n] (pair x (List.replicate 0 false ++ [false, true])) =
      pair x (List.replicate n false ++ [
        ((List.range n).foldl (fun (T : Bool × Bool) (k : ℕ) =>
          ((T.1 && R k false false) || (T.2 && R k true false),
           (T.1 && R k false true) || (T.2 && R k true true))) (false, true)).1,
        ((List.range n).foldl (fun (T : Bool × Bool) (k : ℕ) =>
          ((T.1 && R k false false) || (T.2 && R k true false),
           (T.1 && R k false true) || (T.2 && R k true true))) (false, true)).2]) := by
  intro R x S hS n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, hS]
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]


end Step358

/-! Glue for pnp-359: the chain decision. The step of pnp-357 is made the identity once the counter k reaches
the length of x (a guard from the pnp-051 comparison), so that pnp-214 can iterate it |z| times on the
start state, which is more than |x| times. -/

theorem rev_head (x : List Bool) (n : ℕ) (a b : Bool) :
    (pair x (List.replicate n false ++ [a, b])).reverse.headD false = b := by
  simp [pair]

theorem main : ∀ G : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) G) →
    ∃ C : Lang, InP C ∧ ∀ x : List Bool, C x =
      ((List.range x.length).foldl (fun (T : Bool × Bool) (k : ℕ) =>
        ((T.1 && (G (pair x (List.replicate k false ++ [false, false]))).headD false) ||
            (T.2 && (G (pair x (List.replicate k false ++ [true, false]))).headD false),
         (T.1 && (G (pair x (List.replicate k false ++ [false, true]))).headD false) ||
            (T.2 && (G (pair x (List.replicate k false ++ [true, true]))).headD false)))
        (false, true)).2 := by
  intro G hG
  obtain ⟨S, hS, hSlen, hSeq⟩ := Step357.main G hG
  obtain ⟨d, hd, hdx⟩ := MPP.Solutions.Pnp021.main
  obtain ⟨e, he, hex⟩ := MPP.Solutions.Pnp025.main
  obtain ⟨R, hR, hRx⟩ := Step357.rev_map
  obtain ⟨T, hT, hTx⟩ := MPP.Solutions.Pnp117.main
  obtain ⟨Cs, hCs, hCsx⟩ := MPP.Solutions.Pnp051.main
  obtain ⟨c2, hc2, hc2x⟩ := Step357.list_const false false
  obtain ⟨Dd, hDd, hDdx⟩ := MPP.Solutions.Pnp127.main d c2 hd hc2
  obtain ⟨Mu, hMu, hMux⟩ := MPP.Solutions.Pnp026.main Dd e hDd he
  -- the guard: `Cs (Mu z) = true` iff `|x| + 2 ≤ |w|` for the state `z = pair x w`
  have hstop : ∀ x w : List Bool, Cs (Mu (pair x w)) = true ↔ x.length + 2 ≤ w.length := by
    intro x w
    rw [hMux, hDdx, hc2x, hdx, hex, hCsx]
    simp
  have hstopL : InP (fun z => Cs (Mu z)) := Step357.Shape362.comp_lang hMu hCs
  obtain ⟨c_ft, hc_ft, hc_ftx⟩ := Step357.list_const false true
  obtain ⟨st, hst, hstx⟩ := MPP.Solutions.Pnp026.main id c_ft MPP.Solutions.Pnp037.main hc_ft
  have hst' : ∀ x, st x = pair x [false, true] := fun x => by
    rw [hstx, hc_ftx]
    rfl
  -- the guarded step
  obtain ⟨S', hS'N, hS'x⟩ : ∃ S' : List Bool → List Bool,
      Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) S') ∧
      ∀ z, S' z = if Cs (Mu z) = true then z else S z :=
    ⟨_, Step357.Case363.main (fun z => Cs (Mu z)) id S hstopL MPP.Solutions.Pnp037.main hS,
      fun z => rfl⟩
  have hS'len : ∀ z : List Bool, (S' z).length ≤ z.length + 1 := by
    intro z
    rw [hS'x]
    split_ifs
    · omega
    · exact hSlen z
  obtain ⟨T2, hT2N, hT2x⟩ := MPP.Solutions.Pnp214.main S' 1 hS'N hS'len Polynomial.X
  -- the shape of the iterates of the pnp-357 step from the start state
  have hshape : ∀ (x : List Bool) (n : ℕ), S^[n] (st x) = pair x (List.replicate n false ++ [
      ((List.range n).foldl (fun (T : Bool × Bool) (k : ℕ) =>
        ((T.1 && (G (pair x (List.replicate k false ++ [false, false]))).headD false) ||
            (T.2 && (G (pair x (List.replicate k false ++ [true, false]))).headD false),
         (T.1 && (G (pair x (List.replicate k false ++ [false, true]))).headD false) ||
            (T.2 && (G (pair x (List.replicate k false ++ [true, true]))).headD false)))
        (false, true)).1,
      ((List.range n).foldl (fun (T : Bool × Bool) (k : ℕ) =>
        ((T.1 && (G (pair x (List.replicate k false ++ [false, false]))).headD false) ||
            (T.2 && (G (pair x (List.replicate k false ++ [true, false]))).headD false),
         (T.1 && (G (pair x (List.replicate k false ++ [false, true]))).headD false) ||
            (T.2 && (G (pair x (List.replicate k false ++ [true, true]))).headD false)))
        (false, true)).2]) := by
    intro x n
    rw [hst' x]
    have h := Step358.main (fun k a b => (G (pair x (List.replicate k false ++ [a, b]))).headD false)
      x S (fun k f1 f2 => hSeq x k f1 f2) n
    simp only [List.replicate_zero, List.nil_append] at h
    exact h
  -- the stop test of the states
  have hstopS : ∀ (x : List Bool) (n : ℕ) (a b : Bool),
      Cs (Mu (pair x (List.replicate n false ++ [a, b]))) = true ↔ x.length ≤ n := by
    intro x n a b
    rw [hstop]
    simp
  have hiter : ∀ (x : List Bool) (m : ℕ), S'^[m] (st x) = S^[min m x.length] (st x) := by
    intro x m
    have hstopT : ∀ t, Cs (Mu (S^[t] (st x))) = true ↔ x.length ≤ t := by
      intro t
      rw [hshape x t]
      exact hstopS x t _ _
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, hS'x]
      by_cases hc : x.length ≤ m
      · rw [if_pos ((hstopT _).mpr (by omega))]
        rw [show min (m + 1) x.length = min m x.length by omega]
      · rw [if_neg (mt (hstopT _).mp (by omega))]
        rw [show min m x.length = m by omega, show min (m + 1) x.length = m + 1 by omega,
          Function.iterate_succ_apply']
  refine ⟨fun x => (R (T2 (st x))).headD false,
    Step357.Shape362.comp_lang (Step357.Shape362.comp_map (Step357.Shape362.comp_map hst hT2N) hR)
      MPP.Solutions.Pnp013.main, fun x => ?_⟩
  have hl : min (st x).length x.length = x.length := by
    rw [hst' x, Step357.pair_length]
    simp only [List.length_cons, List.length_nil]
    omega
  show (R (T2 (st x))).headD false = _
  rw [hRx, hT2x, Polynomial.eval_X, hiter, hl, hshape x x.length, rev_head]

end MPP.Solutions.Pnp359

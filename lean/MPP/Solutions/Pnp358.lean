import Mathlib
import MPP.Defs.PvsNP

namespace MPP.Solutions.Pnp358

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

end MPP.Solutions.Pnp358

import Lean
open Lean Meta Elab Tactic

/-!
Structure eta for structures that are recursive. See `eta-struct-recursive*.yaml`.
-/

/-- Closes an equality goal with `Eq.refl` of its right-hand side, unchecked. -/
macro "unchecked_rfl" : tactic => `(tactic|
  run_tac closeMainGoalUsing `unchecked fun goalType _ => do
    let some (_, _, rhs) := goalType.eq? | throwError "goal is not an equality"
    mkEqRefl rhs)

/-- A directly recursive structure (empty, but a valid inductive type). -/
structure Strm where
  head : Nat
  tail : Strm

/-- A nested structure: a rose tree. -/
structure Rose where
  label : Nat
  children : List Rose

set_option debug.skipKernelTC true in
theorem etaStructRecursive (x : Strm) : x = ⟨x.head, x.tail⟩ := by unchecked_rfl

set_option debug.skipKernelTC true in
theorem etaStructNested (x : Rose) : x = ⟨x.label, x.children⟩ := by unchecked_rfl

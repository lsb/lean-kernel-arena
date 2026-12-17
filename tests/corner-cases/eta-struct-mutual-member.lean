import Lean
open Lean Meta Elab Tactic

/-!
Structure eta for a non-recursive member of a recursive mutual block.
See `eta-struct-mutual-member.yaml`.
-/

/-- Closes an equality goal with `Eq.refl` of its right-hand side, unchecked. -/
macro "unchecked_rfl" : tactic => `(tactic|
  run_tac closeMainGoalUsing `unchecked fun goalType _ => do
    let some (_, _, rhs) := goalType.eq? | throwError "goal is not an equality"
    mkEqRefl rhs)

mutual
/-- `Label` itself is not recursive, but `Chain`, in the same block, is. -/
inductive Label : Type
  | mk (val : Bool) : Label
inductive Chain : Type
  | nil : Chain
  | cons (a : Label) (tail : Chain) : Chain
end

set_option debug.skipKernelTC true in
theorem etaMutualMember (a : Label) : a = Label.mk a.1 := by unchecked_rfl

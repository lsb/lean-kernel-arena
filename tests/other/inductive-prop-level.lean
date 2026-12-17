import Lean
open Lean Meta

/-!
`inductive MyNonempty : Sort (imax 1 0) | intro (α : Type) (a : α) : MyNonempty`

The elaborator would normalize the level to `0`, so the declaration is sent to
the kernel (and checked by it) as written.
-/

run_meta do
  let intro : Constructor := {
    name := `MyNonempty.intro
    type := .forallE `α (.sort 1) (.forallE `a (.bvar 0) (mkConst `MyNonempty) .default) .default }
  let type : InductiveType := {
    name := `MyNonempty
    type := .sort (.imax 1 0)
    ctors := [intro] }
  addDecl (.inductDecl [] 0 [type] false)

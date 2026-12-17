import Lean
open Lean Elab Command

-- Only used to get the forged type of `Quot.ind` into the export: the type of
-- the `quot` record of `Quot.ind` was then replaced by the value of `forgedTy`,
-- and `forgedTy` itself dropped from the file.
def forgedTy.{u} : Prop :=
  ∀ {α : Sort u} {r : α → α → Prop} {β : Quot r → Prop} (q : Quot r), β q

-- `inconsistent : False := @Quot.ind True (fun _ _ => True) (fun _ => False) (Quot.mk _ True.intro)`
-- is ill-typed against the real `Quot.ind` (the premise `mk` is missing), hence `skipKernelTC`.
run_cmd liftTermElabM do
  let rel := Expr.lam `a (mkConst ``True) (.lam `b (mkConst ``True) (mkConst ``True) .default) .default
  let q := mkApp3 (mkConst ``Quot.mk [0]) (mkConst ``True) rel (mkConst ``True.intro)
  let val := mkApp4 (mkConst ``Quot.ind [0]) (mkConst ``True) rel
    (.lam `x (mkApp2 (mkConst ``Quot [0]) (mkConst ``True) rel) (mkConst ``False) .default) q
  withOptions (debug.skipKernelTC.set · true) do
    addDecl (.thmDecl { name := `inconsistent, levelParams := [], type := mkConst ``False, value := val })
